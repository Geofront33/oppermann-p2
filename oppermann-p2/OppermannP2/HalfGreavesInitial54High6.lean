import OppermannP2.HalfGreavesInitial54High5

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (380237929546, 182017076896) = (384168181462, 194971890805) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 3200 (0,0) = (384168181462, 194971890805) :=
  @joinHigh rowCost 896 128 3072 (0,0) (380237929546, 182017076896) (384168181462, 194971890805) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (384168181462, 194971890805) = (389225425930, 208543663244) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 3328 (0,0) = (389225425930, 208543663244) :=
  @joinHigh rowCost 768 128 3200 (0,0) (384168181462, 194971890805) (389225425930, 208543663244) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (389225425930, 208543663244) = (392551576425, 222755551466) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 3456 (0,0) = (392551576425, 222755551466) :=
  @joinHigh rowCost 640 128 3328 (0,0) (389225425930, 208543663244) (392551576425, 222755551466) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (392551576425, 222755551466) = (397027466105, 237645837469) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 3584 (0,0) = (397027466105, 237645837469) :=
  @joinHigh rowCost 512 128 3456 (0,0) (392551576425, 222755551466) (397027466105, 237645837469) throughHigh640 high512

end OppermannP2.HalfGreaves.Reduced.Initial54
