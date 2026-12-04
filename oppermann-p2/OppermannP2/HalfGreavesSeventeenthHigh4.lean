import OppermannP2.HalfGreavesSeventeenthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (263421608784, 52658656301) = (267314221419, 57528249764) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 2176 (0,0) = (267314221419, 57528249764) :=
  @joinHigh rowCost 4096 128 2048 (0,0) (263421608784, 52658656301) (267314221419, 57528249764) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (267314221419, 57528249764) = (270860762766, 62558605388) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 2304 (0,0) = (270860762766, 62558605388) :=
  @joinHigh rowCost 3968 128 2176 (0,0) (267314221419, 57528249764) (270860762766, 62558605388) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (270860762766, 62558605388) = (274124146163, 67749618998) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 2432 (0,0) = (274124146163, 67749618998) :=
  @joinHigh rowCost 3840 128 2304 (0,0) (270860762766, 62558605388) (274124146163, 67749618998) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (274124146163, 67749618998) = (277064162172, 73101657078) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 2560 (0,0) = (277064162172, 73101657078) :=
  @joinHigh rowCost 3712 128 2432 (0,0) (274124146163, 67749618998) (277064162172, 73101657078) throughHigh3840 high3712

end OppermannP2.HalfGreaves.Reduced.Seventeenth
