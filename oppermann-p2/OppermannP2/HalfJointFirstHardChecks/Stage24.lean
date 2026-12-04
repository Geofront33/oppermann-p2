import OppermannP2.HalfJointFirstHardChecks.Stage23

namespace OppermannP2.HalfJoint.PackedBase.Stage24

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 384 16 from Stage23.output

private theorem next :
    replay 384 16 Stage23.output = some output := by decide +kernel

theorem checked : replay 0 400 seedPair = some output := by
  exact replay_join (a:=384) (b:=16) (by decide) Stage23.checked next

end OppermannP2.HalfJoint.PackedBase.Stage24
