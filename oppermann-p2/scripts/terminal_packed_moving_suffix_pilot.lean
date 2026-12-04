import TerminalPackedPilot.Second
import OppermannP2.HalfTerminalQuadraticGapWindowFloor

namespace OppermannPackedStagePilot

open OppermannP2.HalfTerminalQuadratic
open LegendreP2.FiniteSieve.Packed (Pair)
open LegendreP2.FiniteSieve.SimdWords (mix)
open Lean Elab Term

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 2000000

elab "sliceSnapshot%" source:ident start:num : term => do
  let name := (← getCurrNamespace) ++ source.getId
  let some (.defnInfo packed) := (← getEnv).find? name
    | throwError "missing packed snapshot"
  let pair (e : Expr) : TermElabM Expr := do
    let #[.lit (.natVal a),.lit (.natVal b)] := e.getAppArgs
      | throwError "the snapshot does not contain literal words"
    let offset := 160*start.getNat
    return mkApp2 (mkConst ``Pair.mk) (mkRawNatLit (a >>> offset)) (mkRawNatLit (b >>> offset))
  return mkAppN (mkConst ``PackedStage.mk) (← packed.value.getAppArgs.mapM pair)

private def movedBefore : PackedStage := sliceSnapshot% before 2167
private def movedAfter : PackedStage := sliceSnapshot% second 2167

private theorem movedBefore_exact :
    (before.suffix (phaseFloor 1602)).suffix (phaseFloor 1604-phaseFloor 1602)=movedBefore := by rfl

private theorem movedAfter_exact : second.suffix (phaseFloor 1604)=movedAfter := by rfl

private theorem moved_computed :
    PackedStage.stepSuffixPruned 2167 14856 (mix 14857 coordinate 0) (suffixPair 2167 base)
      movedBefore EvenPilot.secondGroup false 1602 658=some movedAfter := by
  rfl

theorem moved_window_1604 :
    PackedStage.stepSuffixPruned (phaseFloor 1604) (17023-phaseFloor 1604)
      (mix (17024-phaseFloor 1604) coordinate 0) (suffixPair (phaseFloor 1604) base)
      ((before.suffix (phaseFloor 1602)).suffix (phaseFloor 1604-phaseFloor 1602))
      EvenPilot.secondGroup false 1602 658=some (second.suffix (phaseFloor 1604)) := by
  rw [movedBefore_exact,movedAfter_exact]
  exact moved_computed

#print axioms moved_window_1604

end OppermannPackedStagePilot
