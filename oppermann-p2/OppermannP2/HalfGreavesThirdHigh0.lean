import OppermannP2.HalfGreavesThirdData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (0, 0) = (158552809540, 1797018882) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 128 (0,0) = (158552809540, 1797018882) :=
  high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (158552809540, 1797018882) = (168298859275, 4803909385) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 256 (0,0) = (168298859275, 4803909385) :=
  @joinHigh rowCost 4224 128 128 (0,0) (158552809540, 1797018882) (168298859275, 4803909385) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (168298859275, 4803909385) = (184862004296, 8065070543) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 384 (0,0) = (184862004296, 8065070543) :=
  @joinHigh rowCost 4096 128 256 (0,0) (168298859275, 4803909385) (184862004296, 8065070543) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (184862004296, 8065070543) = (215938089541, 11778999079) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 512 (0,0) = (215938089541, 11778999079) :=
  @joinHigh rowCost 3968 128 384 (0,0) (184862004296, 8065070543) (215938089541, 11778999079) throughHigh4096 high3968

end OppermannP2.HalfGreaves.Reduced.Third
