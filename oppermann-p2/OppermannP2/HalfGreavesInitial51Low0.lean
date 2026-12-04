import OppermannP2.HalfGreavesInitial51Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 32454826133 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 32454826133 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 32342486901 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 64797313034 :=
  @joinLow rowCost 1152 0 64 64 32454826133 32342486901 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 29415484327 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 94212797361 :=
  @joinLow rowCost 1152 0 128 64 64797313034 29415484327 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 28890913524 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 123103710885 :=
  @joinLow rowCost 1152 0 192 64 94212797361 28890913524 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial51
