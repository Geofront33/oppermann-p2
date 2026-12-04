import OppermannP2.HalfGreavesRow37High5

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (223829233001, 55422920473) = (225493025148, 58802475419) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 3200 (0,0) = (225493025148, 58802475419) :=
  @joinHigh rowCost 5632 128 3072 (0,0) (223829233001, 55422920473) (225493025148, 58802475419) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (225493025148, 58802475419) = (227080784246, 62258384850) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 3328 (0,0) = (227080784246, 62258384850) :=
  @joinHigh rowCost 5504 128 3200 (0,0) (225493025148, 58802475419) (227080784246, 62258384850) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (227080784246, 62258384850) = (228598058078, 65791982434) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 3456 (0,0) = (228598058078, 65791982434) :=
  @joinHigh rowCost 5376 128 3328 (0,0) (227080784246, 62258384850) (228598058078, 65791982434) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (228598058078, 65791982434) = (230047115672, 69404478856) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 3584 (0,0) = (230047115672, 69404478856) :=
  @joinHigh rowCost 5248 128 3456 (0,0) (228598058078, 65791982434) (230047115672, 69404478856) throughHigh5376 high5248

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
