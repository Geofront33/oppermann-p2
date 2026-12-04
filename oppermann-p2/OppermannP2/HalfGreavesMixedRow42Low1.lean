import OppermannP2.HalfGreavesMixedRow42Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15342408056 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89371765912 :=
  @joinLow rowCost 1536 0 256 64 74029357856 15342408056 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14197538336 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 103569304248 :=
  @joinLow rowCost 1536 0 320 64 89371765912 14197538336 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13420772955 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 116990077203 :=
  @joinLow rowCost 1536 0 384 64 103569304248 13420772955 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12549218912 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 129539296115 :=
  @joinLow rowCost 1536 0 448 64 116990077203 12549218912 throughLow448 low448

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
