import OppermannP2.HalfGreavesEighthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19110145584 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19110145584 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18357378454 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 37467524038 :=
  @joinLow rowCost 1536 0 64 64 19110145584 18357378454 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17530492553 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 54998016591 :=
  @joinLow rowCost 1536 0 128 64 37467524038 17530492553 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17006405466 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72004422057 :=
  @joinLow rowCost 1536 0 192 64 54998016591 17006405466 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Eighth
