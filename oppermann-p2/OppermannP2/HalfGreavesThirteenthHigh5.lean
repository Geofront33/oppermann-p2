import OppermannP2.HalfGreavesThirteenthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (293605306182, 83132291954) = (296484854731, 89478129812) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 2688 (0,0) = (296484854731, 89478129812) :=
  @joinHigh rowCost 3072 128 2560 (0,0) (293605306182, 83132291954) (296484854731, 89478129812) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (296484854731, 89478129812) = (299130886139, 96024237400) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 2816 (0,0) = (299130886139, 96024237400) :=
  @joinHigh rowCost 2944 128 2688 (0,0) (296484854731, 89478129812) (299130886139, 96024237400) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (299130886139, 96024237400) = (301642670693, 102775397194) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 2944 (0,0) = (301642670693, 102775397194) :=
  @joinHigh rowCost 2816 128 2816 (0,0) (299130886139, 96024237400) (301642670693, 102775397194) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (301642670693, 102775397194) = (304006868702, 109737566521) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 3072 (0,0) = (304006868702, 109737566521) :=
  @joinHigh rowCost 2688 128 2944 (0,0) (301642670693, 102775397194) (304006868702, 109737566521) throughHigh2816 high2688

end OppermannP2.HalfGreaves.Reduced.Thirteenth
