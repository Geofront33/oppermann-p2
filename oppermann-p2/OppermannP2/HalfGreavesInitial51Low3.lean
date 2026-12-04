import OppermannP2.HalfGreavesInitial51Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 14902355246 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 290591199533 :=
  @joinLow rowCost 1152 0 768 64 275688844287 14902355246 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 14288260079 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 304879459612 :=
  @joinLow rowCost 1152 0 832 64 290591199533 14288260079 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 13799744260 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 318679203872 :=
  @joinLow rowCost 1152 0 896 64 304879459612 13799744260 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 13259277744 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 331938481616 :=
  @joinLow rowCost 1152 0 960 64 318679203872 13259277744 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial51
