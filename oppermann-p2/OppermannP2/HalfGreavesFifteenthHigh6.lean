import OppermannP2.HalfGreavesFifteenthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (295195075407, 102606776298) = (297389352006, 109265830600) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 3200 (0,0) = (297389352006, 109265830600) :=
  @joinHigh rowCost 2816 128 3072 (0,0) (295195075407, 102606776298) (297389352006, 109265830600) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (297389352006, 109265830600) = (299483353135, 116127242630) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 3328 (0,0) = (299483353135, 116127242630) :=
  @joinHigh rowCost 2688 128 3200 (0,0) (297389352006, 109265830600) (299483353135, 116127242630) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (299483353135, 116127242630) = (301484395436, 123198460913) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 3456 (0,0) = (301484395436, 123198460913) :=
  @joinHigh rowCost 2560 128 3328 (0,0) (299483353135, 116127242630) (301484395436, 123198460913) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (301484395436, 123198460913) = (303395471394, 130487098487) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 3584 (0,0) = (303395471394, 130487098487) :=
  @joinHigh rowCost 2432 128 3456 (0,0) (301484395436, 123198460913) (303395471394, 130487098487) throughHigh2560 high2432

end OppermannP2.HalfGreaves.Reduced.Fifteenth
