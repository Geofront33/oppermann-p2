import OppermannP2.HalfJointFirstHardChecks.Stage06

namespace OppermannP2.HalfJoint.PackedBase.Stage07

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 112 16 from Stage06.output

private theorem next :
    replay 112 16 Stage06.output = some output := by decide +kernel

theorem checked : replay 0 128 seedPair = some output := by
  exact replay_join (a:=112) (b:=16) (by decide) Stage06.checked next

end OppermannP2.HalfJoint.PackedBase.Stage07
