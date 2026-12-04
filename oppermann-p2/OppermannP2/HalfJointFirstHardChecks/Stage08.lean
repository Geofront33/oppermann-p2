import OppermannP2.HalfJointFirstHardChecks.Stage07

namespace OppermannP2.HalfJoint.PackedBase.Stage08

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 128 16 from Stage07.output

private theorem next :
    replay 128 16 Stage07.output = some output := by decide +kernel

theorem checked : replay 0 144 seedPair = some output := by
  exact replay_join (a:=128) (b:=16) (by decide) Stage07.checked next

end OppermannP2.HalfJoint.PackedBase.Stage08
