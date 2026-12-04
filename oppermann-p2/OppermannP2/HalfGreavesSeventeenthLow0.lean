import OppermannP2.HalfGreavesSeventeenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19633703109 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19633703109 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18881473514 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38515176623 :=
  @joinLow rowCost 1536 0 64 64 19633703109 18881473514 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 18051076801 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56566253424 :=
  @joinLow rowCost 1536 0 128 64 38515176623 18051076801 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17530825730 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74097079154 :=
  @joinLow rowCost 1536 0 192 64 56566253424 17530825730 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Seventeenth
