import OppermannP2.HalfJointFirstHardChecks.Stage22

namespace OppermannP2.HalfJoint.PackedBase.Stage23

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 368 16 from Stage22.output

private theorem next :
    replay 368 16 Stage22.output = some output := by decide +kernel

theorem checked : replay 0 384 seedPair = some output := by
  exact replay_join (a:=368) (b:=16) (by decide) Stage22.checked next

end OppermannP2.HalfJoint.PackedBase.Stage23
