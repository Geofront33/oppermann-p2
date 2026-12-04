module

public import LegendreP2.GreavesFirstSeedWords
public meta import LegendreP2.GreavesFirstNumbers

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Greaves.First
open FiniteSieve
open Packed (Pair)
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def hardSegment (a len : ℕ) := (List.range len).map fun i=>cell (256+4*(a+i)) (260+4*(a+i))

def hardAdvance (a len : ℕ) (w : Pair) := stages shortTop ((hardSegment a len).map Descriptor.group) w

private theorem part_split (a n m : ℕ) : hardSegment a (n+m) = hardSegment a n ++ hardSegment (a+n) m := by
  simp [hardSegment,List.range_add,List.map_append,List.map_map,Function.comp_def,Nat.add_assoc]

theorem hardAdvance_join {a n m : ℕ} {w mid out : Pair}
    (p : hardAdvance a n w=some mid) (q : hardAdvance (a+n) m mid=some out) :
    hardAdvance a (n+m) w=some out := by
  unfold hardAdvance stages at *
  rw [part_split,List.map_append,List.foldlM_append,p]
  exact q

theorem batch_correct (a n : ℕ) (xs : List Descriptor) {w out : Pair}
    (matchCells : hardSegment a n=xs)
    (check : stages shortTop (xs.map Descriptor.group) w=some out) : hardAdvance a n w=some out := by
  simpa [hardAdvance,matchCells] using check

open Lean Meta Elab Command

private def paramExpr (d : Descriptor) := mkAppN (mkConst ``Descriptor.mk)
  (#[d.a,d.b,d.X,d.U,d.count,d.total].map mkNatLit)
private def pairExpr (p : Pair) := mkApp2 (mkConst ``Pair.mk) (mkNatLit p.a) (mkNatLit p.b)
private def somePair (e : Expr) := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``Pair) e
private def decl (n : Name) (t e : Expr) : TermElabM Expr := do
  addDecl (forceExpose := true) (.defnDecl {name:=n,type:=t,value:=e,levelParams:=[],hints:=.regular 1,safety:=.safe})
  return mkConst n
private def prop (n : Name) (t e : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name:=n,type:=t,value:=e,levelParams:=[]})
  return mkConst n

/-- Each small batch checks the proposed ground table transition, checks that
its parameters equal the complete prime-bank cells, then joins both equations. -/
elab "greavesHard% " off:num "," len:num "," chunk:num " from " ident:term : command => liftTermElabM do
  let off := off.getNat; let len := len.getNat; let chunk := chunk.getNat
  unless 0<len && 0<chunk && off+len≤576 do throwError "invalid hard sieve batch"
  let ns ← getCurrNamespace
  let pair := mkConst ``Pair
  let input ← Term.elabTerm ident (some pair)
  let pairTerm ← withTransparency .all (whnf input)
  let #[lo,hi] := pairTerm.getAppArgs | throwError "expected a packed pair"
  let some first ← getNatValue? lo | throwError "expected the positive literal"
  let some second ← getNatValue? hi | throwError "expected the negative literal"
  let w₀ : Pair := ⟨first,second⟩
  let cells := (hardSegment off len).toArray
  let advance := fun a n p=> mkApp3 (mkConst ``hardAdvance) (mkNatLit a) (mkNatLit n) p
  let mut prev := input
  let mut w := w₀
  let mut proof ← mkEqRefl (somePair input)
  let mut i := 0
  while i<len do
    let stop := min len (i+chunk)
    let batch := (cells.extract i stop).toList
    let b ← mkListLit (mkConst ``Descriptor) (batch.map paramExpr)
    let xs ← decl (ns ++ Name.mkSimple s!"batch{i}") (← inferType b) b
    let range := mkApp2 (mkConst ``hardSegment) (mkNatLit (off+i)) (mkNatLit (stop-i))
    let checkedCells ← prop (ns ++ Name.mkSimple s!"cells{i}") (←mkEq range xs) (←mkEqRefl xs)
    let some next := stages shortTop (batch.map Descriptor.group) w | throwError "field guard failed at {off+i}"
    let output ← decl (ns ++ Name.mkSimple s!"state{stop}") pair (pairExpr next)
    let gs ← mkAppM ``List.map #[mkConst ``Descriptor.group,xs]
    let run := mkApp3 (mkConst ``stages) (mkNatLit shortTop) gs prev
    let cert ← prop (ns ++ Name.mkSimple s!"checked{i}") (← mkEq run (somePair output)) (← mkEqRefl (somePair output))
    let combined ← mkAppM ``batch_correct #[mkNatLit (off+i),mkNatLit (stop-i),xs,checkedCells,cert]
    let joined := mkAppN (mkConst ``hardAdvance_join) #[mkNatLit off,mkNatLit i,mkNatLit (stop-i),input,prev,output,proof,combined]
    proof ← prop (ns ++ Name.mkSimple s!"joined{stop}") (←mkEq (advance off stop input) (somePair output)) joined
    prev := output; w := next; i := stop
  let target ← decl (ns ++ `output) pair prev
  discard <| prop (ns ++ `transition) (←mkEq (advance off len input) (somePair target)) proof

end LegendreP2.Greaves.First
