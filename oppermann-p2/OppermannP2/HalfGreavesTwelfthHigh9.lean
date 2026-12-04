import OppermannP2.HalfGreavesTwelfthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (334115845479, 221936335905) = (336472117030, 233304094525) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 4736 (0,0) = (336472117030, 233304094525) :=
  @joinHigh rowCost 896 128 4608 (0,0) (334115845479, 221936335905) (336472117030, 233304094525) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (336472117030, 233304094525) = (338255639250, 245141325415) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 4864 (0,0) = (338255639250, 245141325415) :=
  @joinHigh rowCost 768 128 4736 (0,0) (336472117030, 233304094525) (338255639250, 245141325415) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (338255639250, 245141325415) = (340450017596, 257478643174) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 4992 (0,0) = (340450017596, 257478643174) :=
  @joinHigh rowCost 640 128 4864 (0,0) (338255639250, 245141325415) (340450017596, 257478643174) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (340450017596, 257478643174) = (342286471571, 270366099755) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 5120 (0,0) = (342286471571, 270366099755) :=
  @joinHigh rowCost 512 128 4992 (0,0) (340450017596, 257478643174) (342286471571, 270366099755) throughHigh640 high512

end OppermannP2.HalfGreaves.Reduced.Twelfth
