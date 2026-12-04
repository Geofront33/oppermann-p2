import OppermannP2.HalfGreavesMixedRow40Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20452429032 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20452429032 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19044203068 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39496632100 :=
  @joinLow rowCost 1536 0 64 64 20452429032 19044203068 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17654359269 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57150991369 :=
  @joinLow rowCost 1536 0 128 64 39496632100 17654359269 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16649069083 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73800060452 :=
  @joinLow rowCost 1536 0 192 64 57150991369 16649069083 throughLow192 low192

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
