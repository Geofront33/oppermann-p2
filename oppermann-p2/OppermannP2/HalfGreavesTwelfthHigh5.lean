import OppermannP2.HalfGreavesTwelfthHigh4

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (298053871427, 85965127689) = (300977049499, 92548722703) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 2688 (0,0) = (300977049499, 92548722703) :=
  @joinHigh rowCost 2944 128 2560 (0,0) (298053871427, 85965127689) (300977049499, 92548722703) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (300977049499, 92548722703) = (303663172292, 99343374148) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 2816 (0,0) = (303663172292, 99343374148) :=
  @joinHigh rowCost 2816 128 2688 (0,0) (300977049499, 92548722703) (303663172292, 99343374148) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (303663172292, 99343374148) = (306213014188, 106354405218) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 2944 (0,0) = (306213014188, 106354405218) :=
  @joinHigh rowCost 2688 128 2816 (0,0) (303663172292, 99343374148) (306213014188, 106354405218) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (306213014188, 106354405218) = (308613033380, 113588392775) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 3072 (0,0) = (308613033380, 113588392775) :=
  @joinHigh rowCost 2560 128 2944 (0,0) (306213014188, 106354405218) (308613033380, 113588392775) throughHigh2688 high2560

end OppermannP2.HalfGreaves.Reduced.Twelfth
