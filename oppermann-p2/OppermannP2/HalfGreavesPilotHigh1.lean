import OppermannP2.HalfGreavesPilotHigh0

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc 3584 128 (223790383706, 12670674720) = (240092054693, 17364717285) := by decide +kernel

theorem throughHigh3584 : highAcc 3584 640 (0,0) = (240092054693, 17364717285) :=
  @joinHigh 3584 128 512 (0,0) (223790383706, 12670674720) (240092054693, 17364717285) throughHigh3712 high3584


set_option maxHeartbeats 0 in
private theorem high3456 : highAcc 3456 128 (240092054693, 17364717285) = (259227235003, 22403807591) := by decide +kernel

theorem throughHigh3456 : highAcc 3456 768 (0,0) = (259227235003, 22403807591) :=
  @joinHigh 3456 128 640 (0,0) (240092054693, 17364717285) (259227235003, 22403807591) throughHigh3584 high3456


set_option maxHeartbeats 0 in
private theorem high3328 : highAcc 3328 128 (259227235003, 22403807591) = (268519108417, 27805785350) := by decide +kernel

theorem throughHigh3328 : highAcc 3328 896 (0,0) = (268519108417, 27805785350) :=
  @joinHigh 3328 128 768 (0,0) (259227235003, 22403807591) (268519108417, 27805785350) throughHigh3456 high3328


set_option maxHeartbeats 0 in
private theorem high3200 : highAcc 3200 128 (268519108417, 27805785350) = (281319170151, 33604750715) := by decide +kernel

theorem throughHigh3200 : highAcc 3200 1024 (0,0) = (281319170151, 33604750715) :=
  @joinHigh 3200 128 896 (0,0) (268519108417, 27805785350) (281319170151, 33604750715) throughHigh3328 high3200


end OppermannP2.HalfGreaves.Pilot
