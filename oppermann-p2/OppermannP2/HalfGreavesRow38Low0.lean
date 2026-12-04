import OppermannP2.HalfGreavesRow38Arithmetic

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 20386677140 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 20386677140 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18982576039 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 39369253179 :=
  @joinLow rowCost 1536 0 64 64 20386677140 18982576039 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17596950576 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56966203755 :=
  @joinLow rowCost 1536 0 128 64 39369253179 17596950576 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 16594759659 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73560963414 :=
  @joinLow rowCost 1536 0 192 64 56966203755 16594759659 throughLow192 low192

end OppermannP2.HalfGreaves.MixedPhysical.Row38
