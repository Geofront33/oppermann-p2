import OppermannP2.HalfGreavesNinthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19168696991 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19168696991 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18415599496 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 37584296487 :=
  @joinLow rowCost 1536 0 64 64 19168696991 18415599496 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17587911139 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55172207626 :=
  @joinLow rowCost 1536 0 128 64 37584296487 17587911139 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17063800224 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72236007850 :=
  @joinLow rowCost 1536 0 192 64 55172207626 17063800224 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Ninth
