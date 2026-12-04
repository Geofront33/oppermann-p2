import OppermannP2.HalfJointPackedBase

namespace OppermannP2.HalfJoint.PackedBase.Stage00

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 0

def output := jointBaseStage% 0 16 from seedPair

private theorem next :
    replay 0 16 seedPair = some output := by decide +kernel

theorem checked : replay 0 16 seedPair = some output := by
  exact next

end OppermannP2.HalfJoint.PackedBase.Stage00
