import OppermannP2.HalfGreavesTenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (0, 0) = (141211095997, 1423674900) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 128 (0,0) = (141211095997, 1423674900) :=
  high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (141211095997, 1423674900) = (149891171542, 3801700978) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 256 (0,0) = (149891171542, 3801700978) :=
  @joinHigh rowCost 5120 128 128 (0,0) (141211095997, 1423674900) (149891171542, 3801700978) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (149891171542, 3801700978) = (164642722576, 6375504231) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 384 (0,0) = (164642722576, 6375504231) :=
  @joinHigh rowCost 4992 128 256 (0,0) (149891171542, 3801700978) (164642722576, 6375504231) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (164642722576, 6375504231) = (192319860998, 9300383744) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 512 (0,0) = (192319860998, 9300383744) :=
  @joinHigh rowCost 4864 128 384 (0,0) (164642722576, 6375504231) (192319860998, 9300383744) throughHigh4992 high4864

end OppermannP2.HalfGreaves.Reduced.Tenth
