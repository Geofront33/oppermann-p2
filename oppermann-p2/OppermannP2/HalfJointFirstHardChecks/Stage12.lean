import OppermannP2.HalfJointFirstHardChecks.Stage11

namespace OppermannP2.HalfJoint.PackedBase.Stage12

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 192 16 from Stage11.output

private theorem next :
    replay 192 16 Stage11.output = some output := by decide +kernel

theorem checked : replay 0 208 seedPair = some output := by
  exact replay_join (a:=192) (b:=16) (by decide) Stage11.checked next

end OppermannP2.HalfJoint.PackedBase.Stage12
