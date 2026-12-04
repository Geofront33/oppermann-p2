import OppermannP2.HalfJointFirstHardChecks.Stage04

namespace OppermannP2.HalfJoint.PackedBase.Stage05

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 80 16 from Stage04.output

private theorem next :
    replay 80 16 Stage04.output = some output := by decide +kernel

theorem checked : replay 0 96 seedPair = some output := by
  exact replay_join (a:=80) (b:=16) (by decide) Stage04.checked next

end OppermannP2.HalfJoint.PackedBase.Stage05
