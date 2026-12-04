import OppermannP2.HalfGreavesRow38High6

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (227546603546, 67732242989) = (228913814999, 71327513418) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 3712 (0,0) = (228913814999, 71327513418) :=
  @joinHigh rowCost 5248 128 3584 (0,0) (227546603546, 67732242989) (228913814999, 71327513418) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (228913814999, 71327513418) = (230221077419, 75001660306) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 3840 (0,0) = (230221077419, 75001660306) :=
  @joinHigh rowCost 5120 128 3712 (0,0) (228913814999, 71327513418) (230221077419, 75001660306) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (230221077419, 75001660306) = (231524376103, 78756553788) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 3968 (0,0) = (231524376103, 78756553788) :=
  @joinHigh rowCost 4992 128 3840 (0,0) (230221077419, 75001660306) (231524376103, 78756553788) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (231524376103, 78756553788) = (232923644376, 82595872514) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 4096 (0,0) = (232923644376, 82595872514) :=
  @joinHigh rowCost 4864 128 3968 (0,0) (231524376103, 78756553788) (232923644376, 82595872514) throughHigh4992 high4864

end OppermannP2.HalfGreaves.MixedPhysical.Row38
