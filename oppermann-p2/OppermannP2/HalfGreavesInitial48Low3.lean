import OppermannP2.HalfGreavesInitial48Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 15248599192 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 290069507507 :=
  @joinLow rowCost 1152 0 768 64 274820908315 15248599192 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 14655954828 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 304725462335 :=
  @joinLow rowCost 1152 0 832 64 290069507507 14655954828 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 14193927939 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 318919390274 :=
  @joinLow rowCost 1152 0 896 64 304725462335 14193927939 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 13680503827 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 332599894101 :=
  @joinLow rowCost 1152 0 960 64 318919390274 13680503827 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial48
