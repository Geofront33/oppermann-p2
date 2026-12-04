import OppermannP2.HalfGreavesInitial40Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 16934641599 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 297710936165 :=
  @joinLow rowCost 1152 0 768 64 280776294566 16934641599 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 16280945272 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 313991881437 :=
  @joinLow rowCost 1152 0 832 64 297710936165 16280945272 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 15775976191 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 329767857628 :=
  @joinLow rowCost 1152 0 896 64 313991881437 15775976191 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 15171291086 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 344939148714 :=
  @joinLow rowCost 1152 0 960 64 329767857628 15171291086 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial40
