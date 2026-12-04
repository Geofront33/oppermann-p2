import OppermannP2.HalfGreavesInitial42Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 16486814232 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 294445814671 :=
  @joinLow rowCost 1152 0 768 64 277959000439 16486814232 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 15862711253 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 310308525924 :=
  @joinLow rowCost 1152 0 832 64 294445814671 15862711253 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 15366402881 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 325674928805 :=
  @joinLow rowCost 1152 0 896 64 310308525924 15366402881 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 14760847876 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 340435776681 :=
  @joinLow rowCost 1152 0 960 64 325674928805 14760847876 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial42
