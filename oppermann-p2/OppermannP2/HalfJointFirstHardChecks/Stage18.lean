import OppermannP2.HalfJointFirstHardChecks.Stage17

namespace OppermannP2.HalfJoint.PackedBase.Stage18

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 288 16 from Stage17.output

private theorem next :
    replay 288 16 Stage17.output = some output := by decide +kernel

theorem checked : replay 0 304 seedPair = some output := by
  exact replay_join (a:=288) (b:=16) (by decide) Stage17.checked next

end OppermannP2.HalfJoint.PackedBase.Stage18
