import OppermannP2.HalfGreavesSixteenthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (315023511451, 191056130253) = (317245138914, 200494143547) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 4736 (0,0) = (317245138914, 200494143547) :=
  @joinHigh rowCost 1408 128 4608 (0,0) (315023511451, 191056130253) (317245138914, 200494143547) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (317245138914, 200494143547) = (318926745579, 210280906291) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 4864 (0,0) = (318926745579, 210280906291) :=
  @joinHigh rowCost 1280 128 4736 (0,0) (317245138914, 200494143547) (318926745579, 210280906291) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (318926745579, 210280906291) = (320995730876, 220435636947) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 4992 (0,0) = (320995730876, 220435636947) :=
  @joinHigh rowCost 1152 128 4864 (0,0) (318926745579, 210280906291) (320995730876, 220435636947) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (320995730876, 220435636947) = (322727244624, 230992556793) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 5120 (0,0) = (322727244624, 230992556793) :=
  @joinHigh rowCost 1024 128 4992 (0,0) (320995730876, 220435636947) (322727244624, 230992556793) throughHigh1152 high1024

end OppermannP2.HalfGreaves.Reduced.Sixteenth
