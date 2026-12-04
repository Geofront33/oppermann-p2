import OppermannP2.HalfGreavesSixthLow2

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 13680071749 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 295413396963 :=
  @joinLow rowCost 1152 0 768 64 281733325214 13680071749 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 13117800584 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 308531197547 :=
  @joinLow rowCost 1152 0 832 64 295413396963 13117800584 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 12667807805 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 321199005352 :=
  @joinLow rowCost 1152 0 896 64 308531197547 12667807805 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 12167684033 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 333366689385 :=
  @joinLow rowCost 1152 0 960 64 321199005352 12167684033 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Sixth
