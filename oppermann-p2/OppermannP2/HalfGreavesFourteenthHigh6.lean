import OppermannP2.HalfGreavesFourteenthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (299536179457, 106081374979) = (301762724830, 112993719147) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 3200 (0,0) = (301762724830, 112993719147) :=
  @joinHigh rowCost 2688 128 3072 (0,0) (299536179457, 106081374979) (301762724830, 112993719147) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (301762724830, 112993719147) = (303887520093, 120119885736) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 3328 (0,0) = (303887520093, 120119885736) :=
  @joinHigh rowCost 2560 128 3200 (0,0) (301762724830, 112993719147) (303887520093, 120119885736) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (303887520093, 120119885736) = (305917989487, 127468024205) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 3456 (0,0) = (305917989487, 127468024205) :=
  @joinHigh rowCost 2432 128 3328 (0,0) (303887520093, 120119885736) (305917989487, 127468024205) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (305917989487, 127468024205) = (307857169503, 135046498881) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 3584 (0,0) = (307857169503, 135046498881) :=
  @joinHigh rowCost 2304 128 3456 (0,0) (305917989487, 127468024205) (307857169503, 135046498881) throughHigh2432 high2304

end OppermannP2.HalfGreaves.Reduced.Fourteenth
