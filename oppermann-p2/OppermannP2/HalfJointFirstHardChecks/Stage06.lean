import OppermannP2.HalfJointFirstHardChecks.Stage05

namespace OppermannP2.HalfJoint.PackedBase.Stage06

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 96 16 from Stage05.output

private theorem next :
    replay 96 16 Stage05.output = some output := by decide +kernel

theorem checked : replay 0 112 seedPair = some output := by
  exact replay_join (a:=96) (b:=16) (by decide) Stage05.checked next

end OppermannP2.HalfJoint.PackedBase.Stage06
