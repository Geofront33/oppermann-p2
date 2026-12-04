import OppermannP2.HalfGreavesRow37High6

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (230047115672, 69404478856) = (231429351428, 73097420770) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 3712 (0,0) = (231429351428, 73097420770) :=
  @joinHigh rowCost 5120 128 3584 (0,0) (230047115672, 69404478856) (231429351428, 73097420770) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (231429351428, 73097420770) = (232750979369, 76872348571) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 3840 (0,0) = (232750979369, 76872348571) :=
  @joinHigh rowCost 4992 128 3712 (0,0) (231429351428, 73097420770) (232750979369, 76872348571) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (232750979369, 76872348571) = (234068600016, 80731258374) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 3968 (0,0) = (234068600016, 80731258374) :=
  @joinHigh rowCost 4864 128 3840 (0,0) (232750979369, 76872348571) (234068600016, 80731258374) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (234068600016, 80731258374) = (235483244864, 84678010746) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 4096 (0,0) = (235483244864, 84678010746) :=
  @joinHigh rowCost 4736 128 3968 (0,0) (234068600016, 80731258374) (235483244864, 84678010746) throughHigh4864 high4736

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
