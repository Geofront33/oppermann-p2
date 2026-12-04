import OppermannP2.HalfJointFirstHardChecks.Stage20

namespace OppermannP2.HalfJoint.PackedBase.Stage21

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 336 16 from Stage20.output

private theorem next :
    replay 336 16 Stage20.output = some output := by decide +kernel

theorem checked : replay 0 352 seedPair = some output := by
  exact replay_join (a:=336) (b:=16) (by decide) Stage20.checked next

end OppermannP2.HalfJoint.PackedBase.Stage21
