import OppermannP2.HalfGreavesRow38Arithmetic

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (0, 0) = (98233805911, 719565816) := by decide +kernel

theorem throughHigh8832 : highAcc rowCost 8832 128 (0,0) = (98233805911, 719565816) :=
  high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (98233805911, 719565816) = (104272119334, 1864464451) := by decide +kernel

theorem throughHigh8704 : highAcc rowCost 8704 256 (0,0) = (104272119334, 1864464451) :=
  @joinHigh rowCost 8704 128 128 (0,0) (98233805911, 719565816) (104272119334, 1864464451) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (104272119334, 1864464451) = (114534067879, 3098269847) := by decide +kernel

theorem throughHigh8576 : highAcc rowCost 8576 384 (0,0) = (114534067879, 3098269847) :=
  @joinHigh rowCost 8576 128 256 (0,0) (104272119334, 1864464451) (114534067879, 3098269847) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (114534067879, 3098269847) = (133787729390, 4496443391) := by decide +kernel

theorem throughHigh8448 : highAcc rowCost 8448 512 (0,0) = (133787729390, 4496443391) :=
  @joinHigh rowCost 8448 128 384 (0,0) (114534067879, 3098269847) (133787729390, 4496443391) throughHigh8576 high8448

end OppermannP2.HalfGreaves.MixedPhysical.Row38
