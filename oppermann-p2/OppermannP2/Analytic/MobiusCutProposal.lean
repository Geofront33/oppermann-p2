import OppermannP2.Analytic.MobiusCutReplay

/-! Propose literal endpoints for a directed replay of a truncated sum. -/

namespace OppermannP2.MobiusChebyshev

open Lean Elab Term Meta

set_option compiler.relaxedMetaCheck true

elab "cutState% " step:term "," count:num "," starting:term : term => do
  let stateType := Lean.mkConst ``PsiCarry
  let stepType ← mkArrow stateType stateType
  let step ← elabTermAndSynthesize step (some stepType)
  let initial ← elabTermAndSynthesize starting (some stateType)
  let update ← unsafe evalExpr (PsiCarry → PsiCarry) stepType step
  let state ← unsafe evalExpr PsiCarry stateType initial
  let target := walk update count.getNat state
  return mkApp3 (Lean.mkConst ``PsiCarry.mk) (mkNatLit target.next)
    (toExpr target.low) (toExpr target.high)

end OppermannP2.MobiusChebyshev
