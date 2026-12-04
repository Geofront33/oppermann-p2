import OppermannP2.HalfGreavesThirteenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19405543819 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19405543819 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18652282004 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38057825823 :=
  @joinLow rowCost 1536 0 64 64 19405543819 18652282004 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17822571284 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55880397107 :=
  @joinLow rowCost 1536 0 128 64 38057825823 17822571284 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17299714805 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73180111912 :=
  @joinLow rowCost 1536 0 192 64 55880397107 17299714805 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Thirteenth
