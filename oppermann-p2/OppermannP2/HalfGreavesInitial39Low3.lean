import OppermannP2.HalfGreavesInitial39Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 17206239111 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 299981095753 :=
  @joinLow rowCost 1152 0 768 64 282774856642 17206239111 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 16525482110 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 316506577863 :=
  @joinLow rowCost 1152 0 832 64 299981095753 16525482110 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 15958728153 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 332465306016 :=
  @joinLow rowCost 1152 0 896 64 316506577863 15958728153 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 15348594991 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 347813901007 :=
  @joinLow rowCost 1152 0 960 64 332465306016 15348594991 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial39
