import OppermannP2.HalfGreavesNinthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (195372557204, 9603667478) = (209604174732, 13141121083) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 640 (0,0) = (209604174732, 13141121083) :=
  @joinHigh rowCost 4608 128 512 (0,0) (195372557204, 9603667478) (209604174732, 13141121083) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (209604174732, 13141121083) = (226309490875, 16928106384) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 768 (0,0) = (226309490875, 16928106384) :=
  @joinHigh rowCost 4480 128 640 (0,0) (209604174732, 13141121083) (226309490875, 16928106384) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (226309490875, 16928106384) = (234421443856, 20976245194) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 896 (0,0) = (234421443856, 20976245194) :=
  @joinHigh rowCost 4352 128 768 (0,0) (226309490875, 16928106384) (234421443856, 20976245194) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (234421443856, 20976245194) = (245596100926, 25308955588) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 1024 (0,0) = (245596100926, 25308955588) :=
  @joinHigh rowCost 4224 128 896 (0,0) (234421443856, 20976245194) (245596100926, 25308955588) throughHigh4352 high4224

end OppermannP2.HalfGreaves.Reduced.Ninth
