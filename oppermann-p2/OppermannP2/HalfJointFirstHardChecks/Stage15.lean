import OppermannP2.HalfJointFirstHardChecks.Stage14

namespace OppermannP2.HalfJoint.PackedBase.Stage15

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 240 16 from Stage14.output

private theorem next :
    replay 240 16 Stage14.output = some output := by decide +kernel

theorem checked : replay 0 256 seedPair = some output := by
  exact replay_join (a:=240) (b:=16) (by decide) Stage14.checked next

end OppermannP2.HalfJoint.PackedBase.Stage15
