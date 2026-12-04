import TerminalPackedPilot.Second
import OppermannP2.HalfTerminalQuadraticPackedWindow

namespace OppermannPackedStagePilot

open OppermannP2.HalfTerminalQuadratic
open LegendreP2.FiniteSieve.SimdWords (radix)
open LegendreP2.Joint.Packed (bias view)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

private def localCoordinates : ℕ := bias + (bias+1)*radix + (bias+2)*radix^2

private def cap4 : ℕ := (bias+2231863040491190) + (bias+2231359925894840)*radix +
  (bias+2230855117439844)*radix^2

private def cap5 : ℕ := (bias+2232158265760992) + (bias+2231653848237352)*radix +
  (bias+2231147260864632)*radix^2

theorem checkedStageTwoFour : second.checkSpanWindow 3 localCoordinates 15136 4 cap4=some true := by
  decide +kernel

theorem checkedStageTwoFive : second.checkSpanWindow 3 localCoordinates 15137 5 cap5=some true := by
  decide +kernel

private theorem coordinatesAt {i : ℕ} (live : i < 3) : view localCoordinates i=i := by
  interval_cases i <;> decide +kernel

theorem stageTwoFour (i : Fin 3) : rawOffer second.read (2*(15136+i.val)) 4 ≤ view cap4 i.val :=
  PackedStage.checkSpanWindow_sound (by decide) i.isLt (coordinatesAt i.isLt) checkedStageTwoFour

theorem stageTwoFive (i : Fin 3) : rawOffer second.read (2*(15137+i.val)) 5 ≤ view cap5 i.val :=
  PackedStage.checkSpanWindow_sound (by decide) i.isLt (coordinatesAt i.isLt) checkedStageTwoFive

#print axioms stageTwoFour
#print axioms stageTwoFive

end OppermannPackedStagePilot
