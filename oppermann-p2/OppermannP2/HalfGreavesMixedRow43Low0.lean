import OppermannP2.HalfGreavesMixedRow43Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20545990825 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20545990825 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19131918206 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39677909031 :=
  @joinLow rowCost 1536 0 64 64 20545990825 19131918206 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17736112744 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57414021775 :=
  @joinLow rowCost 1536 0 128 64 39677909031 17736112744 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16726481912 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74140503687 :=
  @joinLow rowCost 1536 0 192 64 57414021775 16726481912 throughLow192 low192

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
