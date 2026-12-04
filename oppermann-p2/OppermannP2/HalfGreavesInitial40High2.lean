import OppermannP2.HalfGreavesInitial40High1

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (386813858958, 65892048377) = (396915319368, 78308654813) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 1152 (0,0) = (396915319368, 78308654813) :=
  @joinHigh rowCost 1152 128 1024 (0,0) (386813858958, 65892048377) (396915319368, 78308654813) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (396915319368, 78308654813) = (406756873139, 91471477966) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 1280 (0,0) = (406756873139, 91471477966) :=
  @joinHigh rowCost 1024 128 1152 (0,0) (396915319368, 78308654813) (406756873139, 91471477966) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (406756873139, 91471477966) = (419937301539, 105473628759) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 1408 (0,0) = (419937301539, 105473628759) :=
  @joinHigh rowCost 896 128 1280 (0,0) (406756873139, 91471477966) (419937301539, 105473628759) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (419937301539, 105473628759) = (431538811680, 120406652390) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 1536 (0,0) = (431538811680, 120406652390) :=
  @joinHigh rowCost 768 128 1408 (0,0) (419937301539, 105473628759) (431538811680, 120406652390) throughHigh896 high768

end OppermannP2.HalfGreaves.Reduced.Initial40
