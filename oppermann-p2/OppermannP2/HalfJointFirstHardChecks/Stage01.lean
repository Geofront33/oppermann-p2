import OppermannP2.HalfJointFirstHardChecks.Stage00

namespace OppermannP2.HalfJoint.PackedBase.Stage01

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 16 16 from Stage00.output

private theorem next :
    replay 16 16 Stage00.output = some output := by decide +kernel

theorem checked : replay 0 32 seedPair = some output := by
  exact replay_join (a:=16) (b:=16) (by decide) Stage00.checked next

end OppermannP2.HalfJoint.PackedBase.Stage01
