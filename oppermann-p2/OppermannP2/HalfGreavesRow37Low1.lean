import OppermannP2.HalfGreavesRow37Low0

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 15218879476 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 88656442626 :=
  @joinLow rowCost 1536 0 256 64 73437563150 15218879476 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 14083627679 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 102740070305 :=
  @joinLow rowCost 1536 0 320 64 88656442626 14083627679 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13313996502 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 116054066807 :=
  @joinLow rowCost 1536 0 384 64 102740070305 13313996502 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12450955904 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 128505022711 :=
  @joinLow rowCost 1536 0 448 64 116054066807 12450955904 throughLow448 low448

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
