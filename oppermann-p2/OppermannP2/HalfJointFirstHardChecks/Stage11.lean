import OppermannP2.HalfJointFirstHardChecks.Stage10

namespace OppermannP2.HalfJoint.PackedBase.Stage11

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 176 16 from Stage10.output

private theorem next :
    replay 176 16 Stage10.output = some output := by decide +kernel

theorem checked : replay 0 192 seedPair = some output := by
  exact replay_join (a:=176) (b:=16) (by decide) Stage10.checked next

end OppermannP2.HalfJoint.PackedBase.Stage11
