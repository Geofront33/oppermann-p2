import OppermannP2.HalfGreavesMixedRow39Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20419904924 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20419904924 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19013717268 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39433622192 :=
  @joinLow rowCost 1536 0 64 64 20419904924 19013717268 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17625956463 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57059578655 :=
  @joinLow rowCost 1536 0 128 64 39433622192 17625956463 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16622193332 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73681771987 :=
  @joinLow rowCost 1536 0 192 64 57059578655 16622193332 throughLow192 low192

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
