import OppermannP2.HalfGreavesInitial50High5

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (410656963910, 219488771554) = (414901635978, 235675602684) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 3200 (0,0) = (414901635978, 235675602684) :=
  @joinHigh rowCost 384 128 3072 (0,0) (410656963910, 219488771554) (414901635978, 235675602684) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (414901635978, 235675602684) = (420363460004, 252727298599) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 3328 (0,0) = (420363460004, 252727298599) :=
  @joinHigh rowCost 256 128 3200 (0,0) (414901635978, 235675602684) (420363460004, 252727298599) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (420363460004, 252727298599) = (423955702539, 270689951838) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 3456 (0,0) = (423955702539, 270689951838) :=
  @joinHigh rowCost 128 128 3328 (0,0) (420363460004, 252727298599) (423955702539, 270689951838) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (423955702539, 270689951838) = (428789663393, 289631889781) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 3584 (0,0) = (428789663393, 289631889781) :=
  @joinHigh rowCost 0 128 3456 (0,0) (423955702539, 270689951838) (428789663393, 289631889781) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial50
