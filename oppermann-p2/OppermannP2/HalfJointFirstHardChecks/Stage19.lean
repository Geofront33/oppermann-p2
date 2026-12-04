import OppermannP2.HalfJointFirstHardChecks.Stage18

namespace OppermannP2.HalfJoint.PackedBase.Stage19

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 304 16 from Stage18.output

private theorem next :
    replay 304 16 Stage18.output = some output := by decide +kernel

theorem checked : replay 0 320 seedPair = some output := by
  exact replay_join (a:=304) (b:=16) (by decide) Stage18.checked next

end OppermannP2.HalfJoint.PackedBase.Stage19
