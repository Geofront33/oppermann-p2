import OppermannP2.HalfGreavesFourteenthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (275043150348, 57810691954) = (279107495893, 63191348376) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 2176 (0,0) = (279107495893, 63191348376) :=
  @joinHigh rowCost 3712 128 2048 (0,0) (275043150348, 57810691954) (279107495893, 63191348376) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (279107495893, 63191348376) = (282810502299, 68755699028) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 2304 (0,0) = (282810502299, 68755699028) :=
  @joinHigh rowCost 3584 128 2176 (0,0) (279107495893, 63191348376) (282810502299, 68755699028) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (282810502299, 68755699028) = (286217858494, 74504268857) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 2432 (0,0) = (286217858494, 74504268857) :=
  @joinHigh rowCost 3456 128 2304 (0,0) (282810502299, 68755699028) (286217858494, 74504268857) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (286217858494, 74504268857) = (289287581091, 80438143427) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 2560 (0,0) = (289287581091, 80438143427) :=
  @joinHigh rowCost 3328 128 2432 (0,0) (286217858494, 74504268857) (289287581091, 80438143427) throughHigh3456 high3328

end OppermannP2.HalfGreaves.Reduced.Fourteenth
