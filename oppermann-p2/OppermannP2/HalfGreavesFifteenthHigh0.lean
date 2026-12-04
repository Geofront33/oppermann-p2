import OppermannP2.HalfGreavesFifteenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (0, 0) = (130978407881, 1223937748) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 128 (0,0) = (130978407881, 1223937748) :=
  high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (130978407881, 1223937748) = (139029492445, 3266233725) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 256 (0,0) = (139029492445, 3266233725) :=
  @joinHigh rowCost 5760 128 128 (0,0) (130978407881, 1223937748) (139029492445, 3266233725) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (139029492445, 3266233725) = (152712090505, 5473995082) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 384 (0,0) = (152712090505, 5473995082) :=
  @joinHigh rowCost 5632 128 256 (0,0) (139029492445, 3266233725) (152712090505, 5473995082) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (152712090505, 5473995082) = (178383639186, 7979770220) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 512 (0,0) = (178383639186, 7979770220) :=
  @joinHigh rowCost 5504 128 384 (0,0) (152712090505, 5473995082) (178383639186, 7979770220) throughHigh5632 high5504

end OppermannP2.HalfGreaves.Reduced.Fifteenth
