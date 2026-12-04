import OppermannP2.HalfGreavesThirteenthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (257635111451, 39369286752) = (263714687400, 44152104571) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 1664 (0,0) = (263714687400, 44152104571) :=
  @joinHigh rowCost 4096 128 1536 (0,0) (257635111451, 39369286752) (263714687400, 44152104571) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (263714687400, 44152104571) = (269583985178, 49138237039) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 1792 (0,0) = (269583985178, 49138237039) :=
  @joinHigh rowCost 3968 128 1664 (0,0) (263714687400, 44152104571) (269583985178, 49138237039) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (269583985178, 49138237039) = (274543216538, 54320128451) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 1920 (0,0) = (274543216538, 54320128451) :=
  @joinHigh rowCost 3840 128 1792 (0,0) (269583985178, 49138237039) (274543216538, 54320128451) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (274543216538, 54320128451) = (279148271995, 59697726108) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 2048 (0,0) = (279148271995, 59697726108) :=
  @joinHigh rowCost 3712 128 1920 (0,0) (274543216538, 54320128451) (279148271995, 59697726108) throughHigh3840 high3712

end OppermannP2.HalfGreaves.Reduced.Thirteenth
