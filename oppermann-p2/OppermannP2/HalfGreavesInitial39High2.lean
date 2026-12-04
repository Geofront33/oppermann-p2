import OppermannP2.HalfGreavesInitial39High1

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (396732163034, 69559596128) = (407092635249, 82712281740) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 1152 (0,0) = (407092635249, 82712281740) :=
  @joinHigh rowCost 1024 128 1024 (0,0) (396732163034, 69559596128) (407092635249, 82712281740) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (407092635249, 82712281740) = (417186536553, 96670426662) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 1280 (0,0) = (417186536553, 96670426662) :=
  @joinHigh rowCost 896 128 1152 (0,0) (407092635249, 82712281740) (417186536553, 96670426662) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (417186536553, 96670426662) = (430704924655, 111535728947) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 1408 (0,0) = (430704924655, 111535728947) :=
  @joinHigh rowCost 768 128 1280 (0,0) (417186536553, 96670426662) (430704924655, 111535728947) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (430704924655, 111535728947) = (442603909415, 127408841686) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 1536 (0,0) = (442603909415, 127408841686) :=
  @joinHigh rowCost 640 128 1408 (0,0) (430704924655, 111535728947) (442603909415, 127408841686) throughHigh768 high640

end OppermannP2.HalfGreaves.Reduced.Initial39
