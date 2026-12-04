import OppermannP2.HalfGreavesFifteenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19521426737 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19521426737 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18768590454 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38290017191 :=
  @joinLow rowCost 1536 0 64 64 19521426737 18768590454 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17938421858 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56228439049 :=
  @joinLow rowCost 1536 0 128 64 38290017191 17938421858 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17416762082 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73645201131 :=
  @joinLow rowCost 1536 0 192 64 56228439049 17416762082 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Fifteenth
