import OppermannP2.HalfGreavesPilotArithmetic

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc 4096 128 (0, 0) = (164318366250, 1930873820) := by decide +kernel

theorem throughHigh4096 : highAcc 4096 128 (0,0) = (164318366250, 1930873820) := high4096


set_option maxHeartbeats 0 in
private theorem high3968 : highAcc 3968 128 (164318366250, 1930873820) = (174418817795, 5163622917) := by decide +kernel

theorem throughHigh3968 : highAcc 3968 256 (0,0) = (174418817795, 5163622917) :=
  @joinHigh 3968 128 128 (0,0) (164318366250, 1930873820) (174418817795, 5163622917) throughHigh4096 high3968


set_option maxHeartbeats 0 in
private theorem high3840 : highAcc 3840 128 (174418817795, 5163622917) = (191584258997, 8672160307) := by decide +kernel

theorem throughHigh3840 : highAcc 3840 384 (0,0) = (191584258997, 8672160307) :=
  @joinHigh 3840 128 256 (0,0) (174418817795, 5163622917) (191584258997, 8672160307) throughHigh3968 high3840


set_option maxHeartbeats 0 in
private theorem high3712 : highAcc 3712 128 (191584258997, 8672160307) = (223790383706, 12670674720) := by decide +kernel

theorem throughHigh3712 : highAcc 3712 512 (0,0) = (223790383706, 12670674720) :=
  @joinHigh 3712 128 384 (0,0) (191584258997, 8672160307) (223790383706, 12670674720) throughHigh3840 high3712


end OppermannP2.HalfGreaves.Pilot
