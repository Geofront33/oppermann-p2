import OppermannP2.HalfGreavesInitial45Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 12078372952 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 400095070473 :=
  @joinLow rowCost 1152 0 1280 64 388016697521 12078372952 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 11693456779 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 411788527252 :=
  @joinLow rowCost 1152 0 1344 64 400095070473 11693456779 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 11348641893 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 423137169145 :=
  @joinLow rowCost 1152 0 1408 64 411788527252 11348641893 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 11010156224 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 434147325369 :=
  @joinLow rowCost 1152 0 1472 64 423137169145 11010156224 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial45
