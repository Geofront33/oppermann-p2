import OppermannP2.HalfGreavesTenthLow0

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14574988174 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 87045902880 :=
  @joinLow rowCost 1536 0 256 64 72470914706 14574988174 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13851428222 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 100897331102 :=
  @joinLow rowCost 1536 0 320 64 87045902880 13851428222 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13429325480 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 114326656582 :=
  @joinLow rowCost 1536 0 384 64 100897331102 13429325480 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12866583355 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 127193239937 :=
  @joinLow rowCost 1536 0 448 64 114326656582 12866583355 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Tenth
