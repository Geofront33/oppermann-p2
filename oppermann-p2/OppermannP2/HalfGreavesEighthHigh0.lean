import OppermannP2.HalfGreavesEighthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (0, 0) = (145766292642, 1517493871) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 128 (0,0) = (145766292642, 1517493871) :=
  high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (145766292642, 1517493871) = (154726370624, 4053392163) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 256 (0,0) = (154726370624, 4053392163) :=
  @joinHigh rowCost 4864 128 128 (0,0) (145766292642, 1517493871) (154726370624, 4053392163) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (154726370624, 4053392163) = (169953778143, 6799548135) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 384 (0,0) = (169953778143, 6799548135) :=
  @joinHigh rowCost 4736 128 256 (0,0) (154726370624, 4053392163) (169953778143, 6799548135) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (169953778143, 6799548135) = (198523727481, 9922035328) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 512 (0,0) = (198523727481, 9922035328) :=
  @joinHigh rowCost 4608 128 384 (0,0) (169953778143, 6799548135) (198523727481, 9922035328) throughHigh4736 high4608

end OppermannP2.HalfGreaves.Reduced.Eighth
