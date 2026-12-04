import OppermannP2.HalfGreavesEleventhLow0

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14590686140 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87298155891 :=
  @joinLow rowCost 1536 0 256 64 72707469751 14590686140 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13866196743 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 101164352634 :=
  @joinLow rowCost 1536 0 320 64 87298155891 13866196743 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13443336864 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 114607689498 :=
  @joinLow rowCost 1536 0 384 64 101164352634 13443336864 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12879549941 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 127487239439 :=
  @joinLow rowCost 1536 0 448 64 114607689498 12879549941 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Eleventh
