import OppermannP2.HalfGreavesInitial45High2

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (383590054827, 92793579321) = (392641867907, 104736560222) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 1664 (0,0) = (392641867907, 104736560222) :=
  @joinHigh rowCost 1280 128 1536 (0,0) (383590054827, 92793579321) (392641867907, 104736560222) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (392641867907, 104736560222) = (401380600154, 117346868851) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 1792 (0,0) = (401380600154, 117346868851) :=
  @joinHigh rowCost 1152 128 1664 (0,0) (392641867907, 104736560222) (401380600154, 117346868851) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (401380600154, 117346868851) = (408764344623, 130629017008) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 1920 (0,0) = (408764344623, 130629017008) :=
  @joinHigh rowCost 1024 128 1792 (0,0) (401380600154, 117346868851) (408764344623, 130629017008) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (408764344623, 130629017008) = (415620760526, 144608689301) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 2048 (0,0) = (415620760526, 144608689301) :=
  @joinHigh rowCost 896 128 1920 (0,0) (408764344623, 130629017008) (415620760526, 144608689301) throughHigh1024 high896

end OppermannP2.HalfGreaves.Reduced.Initial45
