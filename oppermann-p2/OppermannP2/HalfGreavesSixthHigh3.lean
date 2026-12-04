import OppermannP2.HalfGreavesSixthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (287692541120, 49789894319) = (294481400930, 55917925561) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 1664 (0,0) = (294481400930, 55917925561) :=
  @joinHigh rowCost 3200 128 1536 (0,0) (287692541120, 49789894319) (294481400930, 55917925561) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (294481400930, 55917925561) = (301035450115, 62324108008) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 1792 (0,0) = (301035450115, 62324108008) :=
  @joinHigh rowCost 3072 128 1664 (0,0) (294481400930, 55917925561) (301035450115, 62324108008) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (301035450115, 62324108008) = (306573258467, 69000949176) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 1920 (0,0) = (306573258467, 69000949176) :=
  @joinHigh rowCost 2944 128 1792 (0,0) (301035450115, 62324108008) (306573258467, 69000949176) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (306573258467, 69000949176) = (311715570395, 75950723729) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 2048 (0,0) = (311715570395, 75950723729) :=
  @joinHigh rowCost 2816 128 1920 (0,0) (306573258467, 69000949176) (311715570395, 75950723729) throughHigh2944 high2816

end OppermannP2.HalfGreaves.Reduced.Sixth
