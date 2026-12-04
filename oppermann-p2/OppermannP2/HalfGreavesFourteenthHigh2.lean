import OppermannP2.HalfGreavesFourteenthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (227537564093, 21595232509) = (233479599628, 25461379717) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 1152 (0,0) = (233479599628, 25461379717) :=
  @joinHigh rowCost 4736 128 1024 (0,0) (227537564093, 21595232509) (233479599628, 25461379717) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (233479599628, 25461379717) = (239268748905, 29497617280) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 1280 (0,0) = (239268748905, 29497617280) :=
  @joinHigh rowCost 4608 128 1152 (0,0) (233479599628, 25461379717) (239268748905, 29497617280) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (239268748905, 29497617280) = (247021942082, 33722561852) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 1408 (0,0) = (247021942082, 33722561852) :=
  @joinHigh rowCost 4480 128 1280 (0,0) (239268748905, 29497617280) (247021942082, 33722561852) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (247021942082, 33722561852) = (253846359812, 38152670365) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 1536 (0,0) = (253846359812, 38152670365) :=
  @joinHigh rowCost 4352 128 1408 (0,0) (247021942082, 33722561852) (253846359812, 38152670365) throughHigh4480 high4352

end OppermannP2.HalfGreaves.Reduced.Fourteenth
