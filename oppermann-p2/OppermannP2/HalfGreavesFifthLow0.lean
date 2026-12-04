import OppermannP2.HalfGreavesFifthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 33410523980 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 33410523980 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 33355329204 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 66765853184 :=
  @joinLow rowCost 1152 0 64 64 33410523980 33355329204 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 30392736202 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 97158589386 :=
  @joinLow rowCost 1152 0 128 64 66765853184 30392736202 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 29907222622 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 127065812008 :=
  @joinLow rowCost 1152 0 192 64 97158589386 29907222622 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Fifth
