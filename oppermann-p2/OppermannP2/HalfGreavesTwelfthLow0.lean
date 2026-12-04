import OppermannP2.HalfGreavesTwelfthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19346604303 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19346604303 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18593237224 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 37939841527 :=
  @joinLow rowCost 1536 0 64 64 19346604303 18593237224 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17763878043 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55703719570 :=
  @joinLow rowCost 1536 0 128 64 37939841527 17763878043 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17240543662 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72944263232 :=
  @joinLow rowCost 1536 0 192 64 55703719570 17240543662 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Twelfth
