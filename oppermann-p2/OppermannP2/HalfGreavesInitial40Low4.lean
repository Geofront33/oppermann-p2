import OppermannP2.HalfGreavesInitial40Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 14608800799 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 359547949513 :=
  @joinLow rowCost 1152 0 1024 64 344939148714 14608800799 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 14121119795 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 373669069308 :=
  @joinLow rowCost 1152 0 1088 64 359547949513 14121119795 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 13698855228 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 387367924536 :=
  @joinLow rowCost 1152 0 1152 64 373669069308 13698855228 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 13268907954 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 400636832490 :=
  @joinLow rowCost 1152 0 1216 64 387367924536 13268907954 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial40
