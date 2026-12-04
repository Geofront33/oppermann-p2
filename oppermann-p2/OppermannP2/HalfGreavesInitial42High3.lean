import OppermannP2.HalfGreavesInitial42High2

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (410989344457, 108039116345) = (420687715614, 122136955153) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 1664 (0,0) = (420687715614, 122136955153) :=
  @joinHigh rowCost 896 128 1536 (0,0) (410989344457, 108039116345) (420687715614, 122136955153) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (420687715614, 122136955153) = (430050643022, 137070779968) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 1792 (0,0) = (430050643022, 137070779968) :=
  @joinHigh rowCost 768 128 1664 (0,0) (420687715614, 122136955153) (430050643022, 137070779968) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (430050643022, 137070779968) = (437961797810, 152854744678) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 1920 (0,0) = (437961797810, 152854744678) :=
  @joinHigh rowCost 640 128 1792 (0,0) (430050643022, 137070779968) (437961797810, 152854744678) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (437961797810, 152854744678) = (445307957707, 169529332937) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 2048 (0,0) = (445307957707, 169529332937) :=
  @joinHigh rowCost 512 128 1920 (0,0) (437961797810, 152854744678) (445307957707, 169529332937) throughHigh640 high512

end OppermannP2.HalfGreaves.Reduced.Initial42
