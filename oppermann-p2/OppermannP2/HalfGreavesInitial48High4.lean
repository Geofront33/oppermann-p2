import OppermannP2.HalfGreavesInitial48High3

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (389644462993, 124850592709) = (395402285849, 137314378152) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 2176 (0,0) = (395402285849, 137314378152) :=
  @joinHigh rowCost 1152 128 2048 (0,0) (389644462993, 124850592709) (395402285849, 137314378152) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (395402285849, 137314378152) = (400648211591, 150367868775) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 2304 (0,0) = (400648211591, 150367868775) :=
  @joinHigh rowCost 1024 128 2176 (0,0) (395402285849, 137314378152) (400648211591, 150367868775) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (400648211591, 150367868775) = (405475299532, 164034665275) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 2432 (0,0) = (405475299532, 164034665275) :=
  @joinHigh rowCost 896 128 2304 (0,0) (400648211591, 150367868775) (405475299532, 164034665275) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (405475299532, 164034665275) = (409824073212, 178342114669) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 2560 (0,0) = (409824073212, 178342114669) :=
  @joinHigh rowCost 768 128 2432 (0,0) (405475299532, 164034665275) (409824073212, 178342114669) throughHigh896 high768

end OppermannP2.HalfGreaves.Reduced.Initial48
