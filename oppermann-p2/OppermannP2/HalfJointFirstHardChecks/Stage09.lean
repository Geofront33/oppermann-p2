import OppermannP2.HalfJointFirstHardChecks.Stage08

namespace OppermannP2.HalfJoint.PackedBase.Stage09

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 144 16 from Stage08.output

private theorem next :
    replay 144 16 Stage08.output = some output := by decide +kernel

theorem checked : replay 0 160 seedPair = some output := by
  exact replay_join (a:=144) (b:=16) (by decide) Stage08.checked next

end OppermannP2.HalfJoint.PackedBase.Stage09
