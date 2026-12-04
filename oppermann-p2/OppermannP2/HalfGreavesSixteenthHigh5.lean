import OppermannP2.HalfGreavesSixteenthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (281022221631, 75430751329) = (283778360957, 81136450211) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 2688 (0,0) = (283778360957, 81136450211) :=
  @joinHigh rowCost 3456 128 2560 (0,0) (281022221631, 75430751329) (283778360957, 81136450211) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (283778360957, 81136450211) = (286310991019, 87014384399) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 2816 (0,0) = (286310991019, 87014384399) :=
  @joinHigh rowCost 3328 128 2688 (0,0) (283778360957, 81136450211) (286310991019, 87014384399) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (286310991019, 87014384399) = (288715127663, 93068022801) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 2944 (0,0) = (288715127663, 93068022801) :=
  @joinHigh rowCost 3200 128 2816 (0,0) (286310991019, 87014384399) (288715127663, 93068022801) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (288715127663, 93068022801) = (290978002901, 99301815038) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 3072 (0,0) = (290978002901, 99301815038) :=
  @joinHigh rowCost 3072 128 2944 (0,0) (288715127663, 93068022801) (290978002901, 99301815038) throughHigh3200 high3072

end OppermannP2.HalfGreaves.Reduced.Sixteenth
