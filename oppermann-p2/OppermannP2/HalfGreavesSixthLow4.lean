import OppermannP2.HalfGreavesSixthLow3

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 11455064447 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 344821753832 :=
  @joinLow rowCost 1152 0 1024 64 333366689385 11455064447 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 11096634838 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 355918388670 :=
  @joinLow rowCost 1152 0 1088 64 344821753832 11096634838 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 10776920887 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 366695309557 :=
  @joinLow rowCost 1152 0 1152 64 355918388670 10776920887 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 10452682338 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 377147991895 :=
  @joinLow rowCost 1152 0 1216 64 366695309557 10452682338 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Sixth
