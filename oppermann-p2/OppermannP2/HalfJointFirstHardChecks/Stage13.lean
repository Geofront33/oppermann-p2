import OppermannP2.HalfJointFirstHardChecks.Stage12

namespace OppermannP2.HalfJoint.PackedBase.Stage13

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 208 16 from Stage12.output

private theorem next :
    replay 208 16 Stage12.output = some output := by decide +kernel

theorem checked : replay 0 224 seedPair = some output := by
  exact replay_join (a:=208) (b:=16) (by decide) Stage12.checked next

end OppermannP2.HalfJoint.PackedBase.Stage13
