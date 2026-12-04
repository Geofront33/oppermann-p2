import OppermannP2.HalfGreavesSeventhLow0

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14556315679 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 86334462014 :=
  @joinLow rowCost 1536 0 256 64 71778146335 14556315679 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13836273275 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 100170735289 :=
  @joinLow rowCost 1536 0 320 64 86334462014 13836273275 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13417805835 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 113588541124 :=
  @joinLow rowCost 1536 0 384 64 100170735289 13417805835 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12859246215 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 126447787339 :=
  @joinLow rowCost 1536 0 448 64 113588541124 12859246215 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Seventh
