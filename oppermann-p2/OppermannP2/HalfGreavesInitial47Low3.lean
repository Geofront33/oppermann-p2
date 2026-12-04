import OppermannP2.HalfGreavesInitial47Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 15429482585 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 290277018302 :=
  @joinLow rowCost 1152 0 768 64 274847535717 15429482585 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 14847389434 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 305124407736 :=
  @joinLow rowCost 1152 0 832 64 290277018302 14847389434 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 14399129933 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 319523537669 :=
  @joinLow rowCost 1152 0 896 64 305124407736 14399129933 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 13860890997 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 333384428666 :=
  @joinLow rowCost 1152 0 960 64 319523537669 13860890997 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial47
