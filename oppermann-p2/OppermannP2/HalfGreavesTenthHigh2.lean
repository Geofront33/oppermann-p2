import OppermannP2.HalfGreavesTenthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (241758661849, 24493187569) = (248072074605, 28897076067) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 1152 (0,0) = (248072074605, 28897076067) :=
  @joinHigh rowCost 4224 128 1024 (0,0) (241758661849, 24493187569) (248072074605, 28897076067) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (248072074605, 28897076067) = (254223045712, 33500381085) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 1280 (0,0) = (254223045712, 33500381085) :=
  @joinHigh rowCost 4096 128 1152 (0,0) (248072074605, 28897076067) (254223045712, 33500381085) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (254223045712, 33500381085) = (262460813462, 38325072283) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 1408 (0,0) = (262460813462, 38325072283) :=
  @joinHigh rowCost 3968 128 1280 (0,0) (254223045712, 33500381085) (262460813462, 38325072283) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (262460813462, 38325072283) = (269711757300, 43390754427) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 1536 (0,0) = (269711757300, 43390754427) :=
  @joinHigh rowCost 3840 128 1408 (0,0) (262460813462, 38325072283) (269711757300, 43390754427) throughHigh3968 high3840

end OppermannP2.HalfGreaves.Reduced.Tenth
