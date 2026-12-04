import OppermannP2.HalfGreavesSixthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 33513660049 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 33513660049 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 33464786392 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 66978446441 :=
  @joinLow rowCost 1152 0 64 64 33513660049 33464786392 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 30498514052 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 97476960493 :=
  @joinLow rowCost 1152 0 128 64 66978446441 30498514052 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 30017425925 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 127494386418 :=
  @joinLow rowCost 1152 0 192 64 97476960493 30017425925 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Sixth
