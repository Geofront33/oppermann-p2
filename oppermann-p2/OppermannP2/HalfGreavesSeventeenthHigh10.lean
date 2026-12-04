import OppermannP2.HalfGreavesSeventeenthHigh9

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (318067560215, 222550771533) = (320020850411, 233011230622) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 5248 (0,0) = (320020850411, 233011230622) :=
  @joinHigh rowCost 1024 128 5120 (0,0) (318067560215, 222550771533) (320020850411, 233011230622) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (320020850411, 233011230622) = (321682953054, 243888366172) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 5376 (0,0) = (321682953054, 243888366172) :=
  @joinHigh rowCost 896 128 5248 (0,0) (320020850411, 233011230622) (321682953054, 243888366172) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (321682953054, 243888366172) = (323343137007, 255205029729) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 5504 (0,0) = (323343137007, 255205029729) :=
  @joinHigh rowCost 768 128 5376 (0,0) (321682953054, 243888366172) (323343137007, 255205029729) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (323343137007, 255205029729) = (325068358757, 266990144741) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 5632 (0,0) = (325068358757, 266990144741) :=
  @joinHigh rowCost 640 128 5504 (0,0) (323343137007, 255205029729) (325068358757, 266990144741) throughHigh768 high640

end OppermannP2.HalfGreaves.Reduced.Seventeenth
