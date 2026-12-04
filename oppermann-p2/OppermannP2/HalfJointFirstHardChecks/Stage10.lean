import OppermannP2.HalfJointFirstHardChecks.Stage09

namespace OppermannP2.HalfJoint.PackedBase.Stage10

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 160 16 from Stage09.output

private theorem next :
    replay 160 16 Stage09.output = some output := by decide +kernel

theorem checked : replay 0 176 seedPair = some output := by
  exact replay_join (a:=160) (b:=16) (by decide) Stage09.checked next

end OppermannP2.HalfJoint.PackedBase.Stage10
