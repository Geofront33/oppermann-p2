import OppermannP2.HalfGreavesEleventhHigh1

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (238039297820, 23716269866) = (244255581150, 27975647423) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 1152 (0,0) = (244255581150, 27975647423) :=
  @joinHigh rowCost 4352 128 1024 (0,0) (238039297820, 23716269866) (244255581150, 27975647423) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (244255581150, 27975647423) = (250311921932, 32426453081) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 1280 (0,0) = (250311921932, 32426453081) :=
  @joinHigh rowCost 4224 128 1152 (0,0) (244255581150, 27975647423) (250311921932, 32426453081) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (250311921932, 32426453081) = (258422954793, 37089738043) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 1408 (0,0) = (258422954793, 37089738043) :=
  @joinHigh rowCost 4096 128 1280 (0,0) (250311921932, 32426453081) (258422954793, 37089738043) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (258422954793, 37089738043) = (265562345649, 41984241192) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 1536 (0,0) = (265562345649, 41984241192) :=
  @joinHigh rowCost 3968 128 1408 (0,0) (258422954793, 37089738043) (265562345649, 41984241192) throughHigh4096 high3968

end OppermannP2.HalfGreaves.Reduced.Eleventh
