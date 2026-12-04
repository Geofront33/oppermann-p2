import OppermannP2.HalfJointFirstHardChecks.Stage02

namespace OppermannP2.HalfJoint.PackedBase.Stage03

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 48 16 from Stage02.output

private theorem next :
    replay 48 16 Stage02.output = some output := by decide +kernel

theorem checked : replay 0 64 seedPair = some output := by
  exact replay_join (a:=48) (b:=16) (by decide) Stage02.checked next

end OppermannP2.HalfJoint.PackedBase.Stage03
