module

public import LegendreP2.DyadicQuarterFees
public meta import LegendreP2.DyadicFineRun
public meta import LegendreP2.DyadicQuarterFees

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.DyadicBlockMachine.Fine.Quarter
open Lean Meta Elab Command

private def putDef (nm : Name) (typ value : Expr) : TermElabM Expr := do
  addDecl (forceExpose := true) (.defnDecl {name:=nm, type:=typ, value, levelParams:=[],hints:=.regular 1,safety:=.safe})
  return mkConst nm

private def putTheorem (nm : Name) (typ value : Expr) : TermElabM Expr := do
  addDecl (.thmDecl {name:=nm,type:=typ,value,levelParams:=[]})
  return mkConst nm

/-- The evaluator only proposes states. The kernel checks the packed wheel,
every consecutive stage and the agreement of both final words. -/
elab "checkQuarterBlocks% " height:num "," low:num "," high:num "," stride:num : command => liftTermElabM do
  let k:=height.getNat
  let K:=4241
  let a:=low.getNat
  let z:=high.getNat
  let stride:=stride.getNat
  unless 56≤a && a≤z && stride>0 && K>0 do throwError "invalid range"
  let ns ← getCurrNamespace
  let nm := fun (s : String) => Name.str ns s
  let PT := mkConst ``Pair
  let pair := fun (w : Pair) => mkApp4 (mkConst ``Prod.mk [.zero,.zero]) (mkConst ``Nat) (mkConst ``Nat) (mkNatLit w.1) (mkNatLit w.2)
  let someExpr := fun x => mkApp2 (mkConst ``Option.some [.zero]) PT x
  let iter := fun u n w => mkApp4 (mkConst ``run) (mkNatLit K) (mkNatLit u) w (mkNatLit n)
  let some seed := initial k | throwError "seed overflow"
  let some start := run K 56 seed (a-56) | throwError "initial stage failed"
  let initial ← putDef (nm "input") PT (pair start)
  if a==56 then
    let T ← mkEq (mkApp (mkConst ``Quarter.initial) (mkNatLit k)) (someExpr initial)
    discard <| putTheorem (nm "seed_eq") T (←mkEqRefl (someExpr initial))
  let mut anchor := initial
  let mut w := start
  let mut last := a
  let mut eq := (←mkEqRefl (someExpr initial))
  while last<z do
    let next := min z (last+stride)
    let size:=next-last
    let some w' := run K last w size | throwError "overflow in stages {last+1} through {next}"
    let out ← putDef (nm s!"state{next}") PT (pair w')
    let target ← mkEq (iter last size anchor) (someExpr out)
    let step ← putTheorem (nm s!"checked{next}") target (←mkEqRefl (someExpr out))
    let combined ← mkEq (iter a (next-a) initial) (someExpr out)
    eq ← putTheorem (nm s!"combined{next}") combined
      (mkAppN (mkConst ``run_join) #[mkNatLit K,mkNatLit a,mkNatLit (last-a),mkNatLit size,initial,anchor,out,eq,step])
    last:=next
    w:=w'
    anchor:=out
  let dest ← putDef (nm "output") PT anchor
  discard <| putTheorem (nm "transition") (←mkEq (iter a (z-a) initial) (someExpr dest)) eq

end LegendreP2.DyadicBlockMachine.Fine.Quarter
