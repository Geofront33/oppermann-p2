import OppermannP2.HalfGreavesTwelfthHigh1

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (234432641793, 22975771889) = (240554739011, 27097647555) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 1152 (0,0) = (240554739011, 27097647555) :=
  @joinHigh rowCost 4480 128 1024 (0,0) (234432641793, 22975771889) (240554739011, 27097647555) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (240554739011, 27097647555) = (246519317054, 31403423052) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 1280 (0,0) = (246519317054, 31403423052) :=
  @joinHigh rowCost 4352 128 1152 (0,0) (240554739011, 27097647555) (246519317054, 31403423052) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (246519317054, 31403423052) = (254507455478, 35913287537) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 1408 (0,0) = (254507455478, 35913287537) :=
  @joinHigh rowCost 4224 128 1280 (0,0) (246519317054, 31403423052) (254507455478, 35913287537) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (254507455478, 35913287537) = (261538673746, 40645169627) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 1536 (0,0) = (261538673746, 40645169627) :=
  @joinHigh rowCost 4096 128 1408 (0,0) (254507455478, 35913287537) (261538673746, 40645169627) throughHigh4224 high4096

end OppermannP2.HalfGreaves.Reduced.Twelfth
