import OppermannP2.HalfGreavesMixedRow41Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20484270996 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20484270996 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19074052741 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39558323737 :=
  @joinLow rowCost 1536 0 64 64 20484270996 19074052741 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17682175455 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57240499192 :=
  @joinLow rowCost 1536 0 128 64 39558323737 17682175455 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16675400144 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73915899336 :=
  @joinLow rowCost 1536 0 192 64 57240499192 16675400144 throughLow192 low192

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
