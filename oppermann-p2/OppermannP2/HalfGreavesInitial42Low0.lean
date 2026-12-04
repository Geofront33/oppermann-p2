import OppermannP2.HalfGreavesInitial42Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 31206836668 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 31206836668 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 31039789839 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 62246626507 :=
  @joinLow rowCost 1152 0 64 64 31206836668 31039789839 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 28178986411 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 90425612918 :=
  @joinLow rowCost 1152 0 128 64 62246626507 28178986411 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 27627781475 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 118053394393 :=
  @joinLow rowCost 1152 0 192 64 90425612918 27627781475 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial42
