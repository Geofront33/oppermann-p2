import OppermannP2.HalfGreavesThirteenthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (183708523938, 8472007283) = (197090492658, 11585349596) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 640 (0,0) = (197090492658, 11585349596) :=
  @joinHigh rowCost 5120 128 512 (0,0) (183708523938, 8472007283) (197090492658, 11585349596) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (197090492658, 11585349596) = (212798476495, 14914588859) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 768 (0,0) = (212798476495, 14914588859) :=
  @joinHigh rowCost 4992 128 640 (0,0) (197090492658, 11585349596) (212798476495, 14914588859) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (212798476495, 14914588859) = (220426133775, 18469340376) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 896 (0,0) = (220426133775, 18469340376) :=
  @joinHigh rowCost 4864 128 768 (0,0) (212798476495, 14914588859) (220426133775, 18469340376) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (220426133775, 18469340376) = (230933647139, 22269450438) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 1024 (0,0) = (230933647139, 22269450438) :=
  @joinHigh rowCost 4736 128 896 (0,0) (220426133775, 18469340376) (230933647139, 22269450438) throughHigh4864 high4736

end OppermannP2.HalfGreaves.Reduced.Thirteenth
