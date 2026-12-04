import OppermannP2.HalfGreavesMixedRow40Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15294457980 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 89094518432 :=
  @joinLow rowCost 1536 0 256 64 73800060452 15294457980 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14153246801 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 103247765233 :=
  @joinLow rowCost 1536 0 320 64 89094518432 14153246801 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13379148836 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 116626914069 :=
  @joinLow rowCost 1536 0 384 64 103247765233 13379148836 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12510765958 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 129137680027 :=
  @joinLow rowCost 1536 0 448 64 116626914069 12510765958 throughLow448 low448

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
