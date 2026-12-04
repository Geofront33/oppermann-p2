import OppermannP2.HalfGreavesMixedRow42Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20515451580 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20515451580 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 19103285050 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39618736630 :=
  @joinLow rowCost 1536 0 64 64 20515451580 19103285050 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17709421300 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 57328157930 :=
  @joinLow rowCost 1536 0 128 64 39618736630 17709421300 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16701199926 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 74029357856 :=
  @joinLow rowCost 1536 0 192 64 57328157930 16701199926 throughLow192 low192

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
