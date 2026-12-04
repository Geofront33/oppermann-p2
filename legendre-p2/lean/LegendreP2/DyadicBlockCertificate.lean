module

public import LegendreP2.DyadicBlockRun
public meta import LegendreP2.DyadicBlockRun

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicBlockMachine
open Lean Meta Elab Command

theorem iterate_join {K lo j t : ℕ} {x y z : Pair} (a : iterate K lo x j=some y)
    (b : iterate K (lo+j) y t=some z) : iterate K lo x (j+t)=some z := by
  induction t generalizing z with
  | zero =>
    obtain rfl:=Option.some.inj b
    simpa using a
  | succ t ih =>
    simp only [iterate,bind,Option.bind_eq_some_iff] at b ⊢
    obtain ⟨p,h,e⟩:=b
    exact ⟨p,ih h,by simpa [Nat.add_assoc] using e⟩

private def putDef (nm : Name) (typ value : Expr) : TermElabM Expr := do
  addDecl (forceExpose := true) (.defnDecl {name:=nm, type:=typ, value, levelParams:=[],hints:=.regular 1,safety:=.safe})
  return mkConst nm

private def putTheorem (nm : Name) (typ value : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name:=nm,type:=typ,value,levelParams:=[]})
  return mkConst nm

/-- The evaluator only proposes states. The kernel checks the packed wheel,
every consecutive stage and the agreement of both final words. -/
elab "checkDyadicBlock% " height:num "," length:num "," low:num "," high:num "," stride:num : command => liftTermElabM do
  let k:=height.getNat
  let K:=length.getNat
  let a:=low.getNat
  let z:=high.getNat
  let stride:=stride.getNat
  unless 14≤a && a≤z && stride>0 && K>0 do throwError "invalid range"
  let ns ← getCurrNamespace
  let nm := fun (s : String) => Name.str ns s
  let PT := mkConst ``Pair
  let pair := fun (w : Pair) => mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat) (mkNatLit w.1) (mkNatLit w.2)
  let someExpr := fun x => mkApp2 (mkConst ``Option.some [.zero]) PT x
  let iter := fun u n w => mkApp4 (mkConst ``iterate) (mkNatLit K) (mkNatLit u) w (mkNatLit n)
  let some seed := seedWord k K | throwError "seed overflow"
  let some start := iterate K 14 seed (a-14) | throwError "initial stage failed"
  let initial ← putDef (nm "input") PT (pair start)
  if a==14 then
    let T ← mkEq (mkApp2 (mkConst ``seedWord) (mkNatLit k) (mkNatLit K)) (someExpr initial)
    discard <| putTheorem (nm "seed_eq") T (←mkEqRefl (someExpr initial))
  let mut anchor := initial
  let mut w := start
  let mut last := a
  let mut eq := (←mkEqRefl (someExpr initial))
  while last<z do
    let next := min z (last+stride)
    let size:=next-last
    let some w' := iterate K last w size | throwError "overflow in stages {last+1} through {next}"
    let out ← putDef (nm s!"state{next}") PT (pair w')
    let target ← mkEq (iter last size anchor) (someExpr out)
    let step ← putTheorem (nm s!"checked{next}") target (←mkEqRefl (someExpr out))
    let combined ← mkEq (iter a (next-a) initial) (someExpr out)
    eq ← putTheorem (nm s!"combined{next}") combined
      (mkAppN (mkConst ``iterate_join) #[mkNatLit K,mkNatLit a,mkNatLit (last-a),mkNatLit size,initial,anchor,out,eq,step])
    last:=next
    w:=w'
    anchor:=out
  let dest ← putDef (nm "output") PT anchor
  discard <| putTheorem (nm "transition") (←mkEq (iter a (z-a) initial) (someExpr dest)) eq

end LegendreP2.DyadicBlockMachine
