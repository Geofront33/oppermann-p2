import OppermannP2.HalfGreavesTenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19227876421 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19227876421 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18474578960 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 37702455381 :=
  @joinLow rowCost 1536 0 64 64 19227876421 18474578960 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17646219318 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55348674699 :=
  @joinLow rowCost 1536 0 128 64 37702455381 17646219318 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17122240007 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72470914706 :=
  @joinLow rowCost 1536 0 192 64 55348674699 17122240007 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Tenth
