import OppermannP2.HalfGreavesInitial39Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 14822661153 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 362636562160 :=
  @joinLow rowCost 1152 0 1024 64 347813901007 14822661153 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 14351979422 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 376988541582 :=
  @joinLow rowCost 1152 0 1088 64 362636562160 14351979422 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 13922658830 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 390911200412 :=
  @joinLow rowCost 1152 0 1152 64 376988541582 13922658830 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 13479689095 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 404390889507 :=
  @joinLow rowCost 1152 0 1216 64 390911200412 13479689095 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial39
