import OppermannP2.HalfGreavesSixteenthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (221036490833, 20335576248) = (226808753925, 23969107372) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 1152 (0,0) = (226808753925, 23969107372) :=
  @joinHigh rowCost 4992 128 1024 (0,0) (221036490833, 20335576248) (226808753925, 23969107372) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (226808753925, 23969107372) = (232432498937, 27760388516) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 1280 (0,0) = (232432498937, 27760388516) :=
  @joinHigh rowCost 4864 128 1152 (0,0) (226808753925, 23969107372) (232432498937, 27760388516) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (232432498937, 27760388516) = (239964172308, 31726640775) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 1408 (0,0) = (239964172308, 31726640775) :=
  @joinHigh rowCost 4736 128 1280 (0,0) (232432498937, 27760388516) (239964172308, 31726640775) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (239964172308, 31726640775) = (246593606674, 35883022237) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 1536 (0,0) = (246593606674, 35883022237) :=
  @joinHigh rowCost 4608 128 1408 (0,0) (239964172308, 31726640775) (246593606674, 35883022237) throughHigh4736 high4608

end OppermannP2.HalfGreaves.Reduced.Sixteenth
