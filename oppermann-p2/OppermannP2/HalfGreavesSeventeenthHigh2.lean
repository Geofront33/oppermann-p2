import OppermannP2.HalfGreavesSeventeenthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (217923300822, 19746713274) = (223614264433, 23271741700) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 1152 (0,0) = (223614264433, 23271741700) :=
  @joinHigh rowCost 5120 128 1024 (0,0) (217923300822, 19746713274) (223614264433, 23271741700) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (223614264433, 23271741700) = (229158801769, 26948837579) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 1280 (0,0) = (229158801769, 26948837579) :=
  @joinHigh rowCost 4992 128 1152 (0,0) (223614264433, 23271741700) (229158801769, 26948837579) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (229158801769, 26948837579) = (236584395233, 30794582426) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 1408 (0,0) = (236584395233, 30794582426) :=
  @joinHigh rowCost 4864 128 1280 (0,0) (229158801769, 26948837579) (236584395233, 30794582426) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (236584395233, 30794582426) = (243120457285, 34823541456) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 1536 (0,0) = (243120457285, 34823541456) :=
  @joinHigh rowCost 4736 128 1408 (0,0) (236584395233, 30794582426) (243120457285, 34823541456) throughHigh4864 high4736

end OppermannP2.HalfGreaves.Reduced.Seventeenth
