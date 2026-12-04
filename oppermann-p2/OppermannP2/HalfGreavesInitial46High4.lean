import OppermannP2.HalfGreavesInitial46High3

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (406585526602, 137526069078) = (412593689581, 151413817094) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 2176 (0,0) = (412593689581, 151413817094) :=
  @joinHigh rowCost 896 128 2048 (0,0) (406585526602, 137526069078) (412593689581, 151413817094) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (412593689581, 151413817094) = (418067699051, 165991070551) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 2304 (0,0) = (418067699051, 165991070551) :=
  @joinHigh rowCost 768 128 2176 (0,0) (412593689581, 151413817094) (418067699051, 165991070551) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (418067699051, 165991070551) = (423104660382, 181289645921) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 2432 (0,0) = (423104660382, 181289645921) :=
  @joinHigh rowCost 640 128 2304 (0,0) (418067699051, 165991070551) (423104660382, 181289645921) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (423104660382, 181289645921) = (427642511178, 197346376013) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 2560 (0,0) = (427642511178, 197346376013) :=
  @joinHigh rowCost 512 128 2432 (0,0) (423104660382, 181289645921) (427642511178, 197346376013) throughHigh640 high512

end OppermannP2.HalfGreaves.Reduced.Initial46
