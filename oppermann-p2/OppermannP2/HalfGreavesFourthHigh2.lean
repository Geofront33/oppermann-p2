import OppermannP2.HalfGreavesFourthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (266768178592, 30071345796) = (273734703012, 35519951433) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 1152 (0,0) = (273734703012, 35519951433) :=
  @joinHigh rowCost 3456 128 1024 (0,0) (266768178592, 30071345796) (273734703012, 35519951433) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (273734703012, 35519951433) = (280521981475, 41227969574) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 1280 (0,0) = (280521981475, 41227969574) :=
  @joinHigh rowCost 3328 128 1152 (0,0) (273734703012, 35519951433) (280521981475, 41227969574) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (280521981475, 41227969574) = (289611932096, 47224388744) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 1408 (0,0) = (289611932096, 47224388744) :=
  @joinHigh rowCost 3200 128 1280 (0,0) (280521981475, 41227969574) (289611932096, 47224388744) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (289611932096, 47224388744) = (297612973572, 53535511213) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 1536 (0,0) = (297612973572, 53535511213) :=
  @joinHigh rowCost 3072 128 1408 (0,0) (289611932096, 47224388744) (297612973572, 53535511213) throughHigh3200 high3072

end OppermannP2.HalfGreaves.Reduced.Fourth
