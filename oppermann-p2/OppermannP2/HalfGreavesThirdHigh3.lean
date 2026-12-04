import OppermannP2.HalfGreavesThirdHigh2

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (302834253811, 55569347511) = (309980422032, 62454868176) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 1664 (0,0) = (309980422032, 62454868176) :=
  @joinHigh rowCost 2816 128 1536 (0,0) (302834253811, 55569347511) (309980422032, 62454868176) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (309980422032, 62454868176) = (316879421174, 69663377764) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 1792 (0,0) = (316879421174, 69663377764) :=
  @joinHigh rowCost 2688 128 1664 (0,0) (309980422032, 62454868176) (316879421174, 69663377764) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (316879421174, 69663377764) = (322708693123, 77187851471) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 1920 (0,0) = (322708693123, 77187851471) :=
  @joinHigh rowCost 2560 128 1792 (0,0) (316879421174, 69663377764) (322708693123, 77187851471) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (322708693123, 77187851471) = (328121653047, 85032355526) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 2048 (0,0) = (328121653047, 85032355526) :=
  @joinHigh rowCost 2432 128 1920 (0,0) (322708693123, 77187851471) (328121653047, 85032355526) throughHigh2560 high2432

end OppermannP2.HalfGreaves.Reduced.Third
