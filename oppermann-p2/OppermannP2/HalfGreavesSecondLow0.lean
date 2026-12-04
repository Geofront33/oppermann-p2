import OppermannP2.HalfGreavesSecondData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low0 : lowPart secondCost 1152 0 64 = 33080267713 := by decide +kernel
theorem throughLow64 : lowPart secondCost 1152 0 64 = 33080267713 := low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart secondCost 1152 64 64 = 33004956606 := by decide +kernel
theorem throughLow128 : lowPart secondCost 1152 0 128 = 66085224319 :=
  @joinLow secondCost 1152 0 64 64 33080267713 33004956606 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart secondCost 1152 128 64 = 30054273048 := by decide +kernel
theorem throughLow192 : lowPart secondCost 1152 0 192 = 96139497367 :=
  @joinLow secondCost 1152 0 128 64 66085224319 30054273048 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart secondCost 1152 192 64 = 29554751341 := by decide +kernel
theorem throughLow256 : lowPart secondCost 1152 0 256 = 125694248708 :=
  @joinLow secondCost 1152 0 192 64 96139497367 29554751341 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Second
