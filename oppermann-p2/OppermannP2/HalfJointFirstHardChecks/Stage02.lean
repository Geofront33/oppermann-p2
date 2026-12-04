import OppermannP2.HalfJointFirstHardChecks.Stage01

namespace OppermannP2.HalfJoint.PackedBase.Stage02

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 32 16 from Stage01.output

private theorem next :
    replay 32 16 Stage01.output = some output := by decide +kernel

theorem checked : replay 0 48 seedPair = some output := by
  exact replay_join (a:=32) (b:=16) (by decide) Stage01.checked next

end OppermannP2.HalfJoint.PackedBase.Stage02
