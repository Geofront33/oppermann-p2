import OppermannP2.HalfGreavesSixthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (205141185064, 10608180153) = (220084383469, 14523323127) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 640 (0,0) = (220084383469, 14523323127) :=
  @joinHigh rowCost 4224 128 512 (0,0) (205141185064, 10608180153) (220084383469, 14523323127) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (220084383469, 14523323127) = (237624965419, 18718597154) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 768 (0,0) = (237624965419, 18718597154) :=
  @joinHigh rowCost 4096 128 640 (0,0) (220084383469, 14523323127) (237624965419, 18718597154) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (237624965419, 18718597154) = (246142516049, 23207535615) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 896 (0,0) = (246142516049, 23207535615) :=
  @joinHigh rowCost 3968 128 768 (0,0) (237624965419, 18718597154) (246142516049, 23207535615) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (246142516049, 23207535615) = (257875905972, 28016894499) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 1024 (0,0) = (257875905972, 28016894499) :=
  @joinHigh rowCost 3840 128 896 (0,0) (246142516049, 23207535615) (257875905972, 28016894499) throughHigh3968 high3840

end OppermannP2.HalfGreaves.Reduced.Sixth
