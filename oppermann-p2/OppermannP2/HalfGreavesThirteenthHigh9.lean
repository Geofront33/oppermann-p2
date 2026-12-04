import OppermannP2.HalfGreavesThirteenthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (329056159526, 213523002371) = (331488132126, 224356135463) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 4736 (0,0) = (331488132126, 224356135463) :=
  @joinHigh rowCost 1024 128 4608 (0,0) (329056159526, 213523002371) (331488132126, 224356135463) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (331488132126, 224356135463) = (333106809873, 235619114029) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 4864 (0,0) = (333106809873, 235619114029) :=
  @joinHigh rowCost 896 128 4736 (0,0) (331488132126, 224356135463) (333106809873, 235619114029) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (333106809873, 235619114029) = (335518814735, 247349586062) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 4992 (0,0) = (335518814735, 247349586062) :=
  @joinHigh rowCost 768 128 4864 (0,0) (333106809873, 235619114029) (335518814735, 247349586062) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (335518814735, 247349586062) = (337056668287, 259579689661) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 5120 (0,0) = (337056668287, 259579689661) :=
  @joinHigh rowCost 640 128 4992 (0,0) (335518814735, 247349586062) (337056668287, 259579689661) throughHigh768 high640

end OppermannP2.HalfGreaves.Reduced.Thirteenth
