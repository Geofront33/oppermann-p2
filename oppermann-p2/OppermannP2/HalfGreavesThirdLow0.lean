import OppermannP2.HalfGreavesThirdData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 33193947099 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 33193947099 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 33125534591 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 66319481690 :=
  @joinLow rowCost 1152 0 64 64 33193947099 33125534591 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 30170725215 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 96490206905 :=
  @joinLow rowCost 1152 0 128 64 66319481690 30170725215 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 29675991623 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 126166198528 :=
  @joinLow rowCost 1152 0 192 64 96490206905 29675991623 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Third
