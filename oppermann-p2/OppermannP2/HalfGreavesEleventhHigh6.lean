import OppermannP2.HalfGreavesEleventhHigh5

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (313360926201, 117648104287) = (315690235207, 125415249602) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 3200 (0,0) = (315690235207, 125415249602) :=
  @joinHigh rowCost 2304 128 3072 (0,0) (313360926201, 117648104287) (315690235207, 125415249602) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (315690235207, 125415249602) = (317913097944, 133436646531) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 3328 (0,0) = (317913097944, 133436646531) :=
  @joinHigh rowCost 2176 128 3200 (0,0) (315690235207, 125415249602) (317913097944, 133436646531) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (317913097944, 133436646531) = (320037281309, 141723073293) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 3456 (0,0) = (320037281309, 141723073293) :=
  @joinHigh rowCost 2048 128 3328 (0,0) (317913097944, 133436646531) (320037281309, 141723073293) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (320037281309, 141723073293) = (322065961941, 150285731150) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 3584 (0,0) = (322065961941, 150285731150) :=
  @joinHigh rowCost 1920 128 3456 (0,0) (320037281309, 141723073293) (322065961941, 150285731150) throughHigh2048 high1920

end OppermannP2.HalfGreaves.Reduced.Eleventh
