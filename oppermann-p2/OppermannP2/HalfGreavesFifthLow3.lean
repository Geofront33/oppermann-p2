import OppermannP2.HalfGreavesFifthLow2

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 13727020002 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 294702011683 :=
  @joinLow rowCost 1152 0 768 64 280974991681 13727020002 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 13165848337 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 307867860020 :=
  @joinLow rowCost 1152 0 832 64 294702011683 13165848337 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 12717562610 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 320585422630 :=
  @joinLow rowCost 1152 0 896 64 307867860020 12717562610 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 12219023408 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 332804446038 :=
  @joinLow rowCost 1152 0 960 64 320585422630 12219023408 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Fifth
