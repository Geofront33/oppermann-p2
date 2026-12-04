import OppermannP2.HalfJointFirstHardChecks.Stage19

namespace OppermannP2.HalfJoint.PackedBase.Stage20

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 320 16 from Stage19.output

private theorem next :
    replay 320 16 Stage19.output = some output := by decide +kernel

theorem checked : replay 0 336 seedPair = some output := by
  exact replay_join (a:=320) (b:=16) (by decide) Stage19.checked next

end OppermannP2.HalfJoint.PackedBase.Stage20
