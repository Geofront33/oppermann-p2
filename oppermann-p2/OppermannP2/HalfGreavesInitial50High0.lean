import OppermannP2.HalfGreavesInitial50Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (0, 0) = (180750202875, 2339074254) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 128 (0,0) = (180750202875, 2339074254) :=
  high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (180750202875, 2339074254) = (191860699574, 6261778300) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 256 (0,0) = (191860699574, 6261778300) :=
  @joinHigh rowCost 3328 128 128 (0,0) (180750202875, 2339074254) (191860699574, 6261778300) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (191860699574, 6261778300) = (210742684897, 10527549339) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 384 (0,0) = (210742684897, 10527549339) :=
  @joinHigh rowCost 3200 128 256 (0,0) (191860699574, 6261778300) (210742684897, 10527549339) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (210742684897, 10527549339) = (246169422077, 15399066779) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 512 (0,0) = (246169422077, 15399066779) :=
  @joinHigh rowCost 3072 128 384 (0,0) (210742684897, 10527549339) (246169422077, 15399066779) throughHigh3200 high3072

end OppermannP2.HalfGreaves.Reduced.Initial50
