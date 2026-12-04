import OppermannP2.HalfGreavesFourthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (297612973572, 53535511213) = (304635931997, 60153563903) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 1664 (0,0) = (304635931997, 60153563903) :=
  @joinHigh rowCost 2944 128 1536 (0,0) (297612973572, 53535511213) (304635931997, 60153563903) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (304635931997, 60153563903) = (311415982878, 67078558683) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 1792 (0,0) = (311415982878, 67078558683) :=
  @joinHigh rowCost 2816 128 1664 (0,0) (304635931997, 60153563903) (311415982878, 67078558683) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (311415982878, 67078558683) = (317144750139, 74303269606) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 1920 (0,0) = (317144750139, 74303269606) :=
  @joinHigh rowCost 2688 128 1792 (0,0) (311415982878, 67078558683) (317144750139, 74303269606) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (317144750139, 74303269606) = (322464383167, 81831089883) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 2048 (0,0) = (322464383167, 81831089883) :=
  @joinHigh rowCost 2560 128 1920 (0,0) (317144750139, 74303269606) (322464383167, 81831089883) throughHigh2688 high2560

end OppermannP2.HalfGreaves.Reduced.Fourth
