import OppermannP2.HalfJointFirstHardChecks.Stage15

namespace OppermannP2.HalfJoint.PackedBase.Stage16

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 256 16 from Stage15.output

private theorem next :
    replay 256 16 Stage15.output = some output := by decide +kernel

theorem checked : replay 0 272 seedPair = some output := by
  exact replay_join (a:=256) (b:=16) (by decide) Stage15.checked next

end OppermannP2.HalfJoint.PackedBase.Stage16
