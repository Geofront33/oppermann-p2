import OppermannP2.HalfGreavesSeventhData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19052688394 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19052688394 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18300400334 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 37353088728 :=
  @joinLow rowCost 1536 0 64 64 19052688394 18300400334 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17474467922 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 54827556650 :=
  @joinLow rowCost 1536 0 128 64 37353088728 17474467922 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16950589685 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 71778146335 :=
  @joinLow rowCost 1536 0 192 64 54827556650 16950589685 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Seventh
