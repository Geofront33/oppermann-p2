import OppermannP2.HalfGreavesRow38Low0

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15244570769 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88805534183 :=
  @joinLow rowCost 1536 0 256 64 73560963414 15244570769 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14107262239 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102912796422 :=
  @joinLow rowCost 1536 0 320 64 88805534183 14107262239 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13336070886 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 116248867308 :=
  @joinLow rowCost 1536 0 384 64 102912796422 13336070886 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12471159891 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 128720027199 :=
  @joinLow rowCost 1536 0 448 64 116248867308 12471159891 throughLow448 low448

end OppermannP2.HalfGreaves.MixedPhysical.Row38
