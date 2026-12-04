import OppermannP2.HalfGreavesSixteenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19578065623 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19578065623 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18825516252 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38403581875 :=
  @joinLow rowCost 1536 0 64 64 19578065623 18825516252 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17995211499 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56398793374 :=
  @joinLow rowCost 1536 0 128 64 38403581875 17995211499 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17474237935 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73873031309 :=
  @joinLow rowCost 1536 0 192 64 56398793374 17474237935 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Sixteenth
