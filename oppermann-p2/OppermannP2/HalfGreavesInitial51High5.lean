import OppermannP2.HalfGreavesInitial51High4

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (385716774788, 154664189733) = (389499711117, 167375549816) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 2688 (0,0) = (389499711117, 167375549816) :=
  @joinHigh rowCost 1024 128 2560 (0,0) (385716774788, 154664189733) (389499711117, 167375549816) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (389499711117, 167375549816) = (392975870025, 180641101662) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 2816 (0,0) = (392975870025, 180641101662) :=
  @joinHigh rowCost 896 128 2688 (0,0) (389499711117, 167375549816) (392975870025, 180641101662) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (392975870025, 180641101662) = (397745347627, 194508371617) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 2944 (0,0) = (397745347627, 194508371617) :=
  @joinHigh rowCost 768 128 2816 (0,0) (392975870025, 180641101662) (397745347627, 194508371617) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (397745347627, 194508371617) = (402582131499, 209078175459) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 3072 (0,0) = (402582131499, 209078175459) :=
  @joinHigh rowCost 640 128 2944 (0,0) (397745347627, 194508371617) (402582131499, 209078175459) throughHigh768 high640

end OppermannP2.HalfGreaves.Reduced.Initial51
