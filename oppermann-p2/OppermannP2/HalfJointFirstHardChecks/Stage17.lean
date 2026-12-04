import OppermannP2.HalfJointFirstHardChecks.Stage16

namespace OppermannP2.HalfJoint.PackedBase.Stage17

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 272 16 from Stage16.output

private theorem next :
    replay 272 16 Stage16.output = some output := by decide +kernel

theorem checked : replay 0 288 seedPair = some output := by
  exact replay_join (a:=272) (b:=16) (by decide) Stage16.checked next

end OppermannP2.HalfJoint.PackedBase.Stage17
