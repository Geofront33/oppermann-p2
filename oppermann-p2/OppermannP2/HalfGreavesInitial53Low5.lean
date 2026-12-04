import OppermannP2.HalfGreavesInitial53Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 11056319008 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 391645384165 :=
  @joinLow rowCost 1152 0 1280 64 380589065157 11056319008 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 10713591637 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 402358975802 :=
  @joinLow rowCost 1152 0 1344 64 391645384165 10713591637 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 10401621149 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 412760596951 :=
  @joinLow rowCost 1152 0 1408 64 402358975802 10401621149 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 10088879151 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 422849476102 :=
  @joinLow rowCost 1152 0 1472 64 412760596951 10088879151 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial53
