import OppermannP2.HalfJointFirstHardChecks.Stage03

namespace OppermannP2.HalfJoint.PackedBase.Stage04

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 64 16 from Stage03.output

private theorem next :
    replay 64 16 Stage03.output = some output := by decide +kernel

theorem checked : replay 0 80 seedPair = some output := by
  exact replay_join (a:=64) (b:=16) (by decide) Stage03.checked next

end OppermannP2.HalfJoint.PackedBase.Stage04
