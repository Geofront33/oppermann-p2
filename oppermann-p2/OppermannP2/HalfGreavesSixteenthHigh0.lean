import OppermannP2.HalfGreavesSixteenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (0, 0) = (129107287768, 1189061128) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 128 (0,0) = (129107287768, 1189061128) :=
  high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (129107287768, 1189061128) = (137043356839, 3172788658) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 256 (0,0) = (137043356839, 3172788658) :=
  @joinHigh rowCost 5888 128 128 (0,0) (129107287768, 1189061128) (137043356839, 3172788658) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (137043356839, 3172788658) = (150530489212, 5316763485) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 384 (0,0) = (150530489212, 5316763485) :=
  @joinHigh rowCost 5760 128 256 (0,0) (137043356839, 3172788658) (150530489212, 5316763485) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (150530489212, 5316763485) = (175835301484, 7749588321) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 512 (0,0) = (175835301484, 7749588321) :=
  @joinHigh rowCost 5632 128 384 (0,0) (150530489212, 5316763485) (175835301484, 7749588321) throughHigh5760 high5632

end OppermannP2.HalfGreaves.Reduced.Sixteenth
