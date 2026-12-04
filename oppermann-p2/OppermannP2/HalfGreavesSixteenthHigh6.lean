import OppermannP2.HalfGreavesSixteenthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (290978002901, 99301815038) = (293140932692, 105721451803) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 3200 (0,0) = (293140932692, 105721451803) :=
  @joinHigh rowCost 2944 128 3072 (0,0) (290978002901, 99301815038) (293140932692, 105721451803) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (293140932692, 105721451803) = (295205019519, 112332829050) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 3328 (0,0) = (295205019519, 112332829050) :=
  @joinHigh rowCost 2816 128 3200 (0,0) (293140932692, 105721451803) (295205019519, 112332829050) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (295205019519, 112332829050) = (297177475501, 119142764715) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 3456 (0,0) = (297177475501, 119142764715) :=
  @joinHigh rowCost 2688 128 3328 (0,0) (295205019519, 112332829050) (297177475501, 119142764715) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (297177475501, 119142764715) = (299061250374, 126158198077) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 3584 (0,0) = (299061250374, 126158198077) :=
  @joinHigh rowCost 2560 128 3456 (0,0) (297177475501, 119142764715) (299061250374, 126158198077) throughHigh2688 high2560

end OppermannP2.HalfGreaves.Reduced.Sixteenth
