import OppermannP2.HalfJointFirstHardChecks.Stage13

namespace OppermannP2.HalfJoint.PackedBase.Stage14

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 224 16 from Stage13.output

private theorem next :
    replay 224 16 Stage13.output = some output := by decide +kernel

theorem checked : replay 0 240 seedPair = some output := by
  exact replay_join (a:=224) (b:=16) (by decide) Stage13.checked next

end OppermannP2.HalfJoint.PackedBase.Stage14
