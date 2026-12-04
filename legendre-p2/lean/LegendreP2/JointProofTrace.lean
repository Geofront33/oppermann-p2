module

public import LegendreP2.JointProgram
public meta import LegendreP2.JointProgram

@[expose] public section

set_option compiler.relaxedMetaCheck true

namespace LegendreP2.Joint.Packed
open FiniteSieve
open FiniteSieve.Packed (Pair)
open Lean Meta Elab Command

private def packedPair (x : Pair) := mkApp2 (mkConst ``Pair.mk) (mkNatLit x.a) (mkNatLit x.b)
private def packedState (s : State) := mkAppN (mkConst ``State.mk) #[packedPair s.hard,mkNatLit s.up₀,
    mkNatLit s.down₀,mkNatLit s.up₁,mkNatLit s.down₁]
private def someState (s : Lean.Expr) := mkApp2 (mkConst ``Option.some [.zero]) (mkConst ``State) s

private def natural (e : Lean.Expr) : TermElabM ℕ := do
  let some n ← withTransparency .all (getNatValue? (←whnf e)) | throwError "missing natural word"
  return n

private def readPair (e : Lean.Expr) : TermElabM Pair := do
  let x←withTransparency .all (whnf e)
  let #[a,b]:=x.getAppArgs | throwError "missing packed pair"
  return ⟨←natural a,←natural b⟩

private def readState (e : Lean.Expr) : TermElabM State := do
  let x←withTransparency .all (whnf e)
  let #[h,a,b,c,d]:=x.getAppArgs | throwError "missing joint state"
  return ⟨←readPair h,←natural a,←natural b,←natural c,←natural d⟩

private def stateDecl (name : Name) (s : State) : TermElabM Lean.Expr := do
  addDecl (forceExpose := true) (.defnDecl { name,levelParams:=[],type:=mkConst ``State,value:=packedState s,hints:=.regular 1,safety:=.safe })
  return mkConst name

private def checked (name : Name) (x y : Lean.Expr) : TermElabM Unit := do
  addDecl (.thmDecl {name,levelParams:=[],type:=←mkEq x y,value:=←mkEqRefl y})

elab "jointSeed%" : command => liftTermElabM do
  let ns←getCurrNamespace
  let base:=mkConst ``Greaves.Joint25600.Hard7.output
  let data←readPair base
  let some s:=start data | throwError "joint seed overflow"
  let st←stateDecl (ns++`output) s
  checked (ns++`transition) (mkApp (mkConst ``start) base) (someState st)

elab "jointBlock% " ix:num " from " input:term : command => liftTermElabM do
  let ns←getCurrNamespace
  let i:=ix.getNat
  let base:=mkConst ``Greaves.Joint25600.Hard7.output
  let data←readPair base
  let src←Term.elabTerm input (some (mkConst ``State))
  let prev←readState src
  let some s:=update data prev (group i) | throwError "joint medium-block overflow at {i}"
  let st←stateDecl (ns++`output) s
  checked (ns++`transition) (mkApp3 (mkConst ``update) base src (mkApp (mkConst ``group) (mkNatLit i))) (someState st)

end LegendreP2.Joint.Packed
