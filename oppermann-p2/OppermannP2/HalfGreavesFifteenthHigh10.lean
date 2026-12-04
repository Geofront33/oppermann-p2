import OppermannP2.HalfGreavesFifteenthHigh9

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (327286909786, 239946201158) = (329296817090, 251465473729) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 5248 (0,0) = (329296817090, 251465473729) :=
  @joinHigh rowCost 768 128 5120 (0,0) (327286909786, 239946201158) (329296817090, 251465473729) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (329296817090, 251465473729) = (331007096621, 263472186434) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 5376 (0,0) = (331007096621, 263472186434) :=
  @joinHigh rowCost 640 128 5248 (0,0) (329296817090, 251465473729) (331007096621, 263472186434) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (331007096621, 263472186434) = (332715401847, 275996058478) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 5504 (0,0) = (332715401847, 275996058478) :=
  @joinHigh rowCost 512 128 5376 (0,0) (331007096621, 263472186434) (332715401847, 275996058478) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (332715401847, 275996058478) = (334490630025, 289074284734) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 5632 (0,0) = (334490630025, 289074284734) :=
  @joinHigh rowCost 384 128 5504 (0,0) (332715401847, 275996058478) (334490630025, 289074284734) throughHigh512 high384

end OppermannP2.HalfGreaves.Reduced.Fifteenth
