import OppermannP2.HalfJointFirstHardChecks.Stage21

namespace OppermannP2.HalfJoint.PackedBase.Stage22

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 352 16 from Stage21.output

private theorem next :
    replay 352 16 Stage21.output = some output := by decide +kernel

theorem checked : replay 0 368 seedPair = some output := by
  exact replay_join (a:=352) (b:=16) (by decide) Stage21.checked next

end OppermannP2.HalfJoint.PackedBase.Stage22
