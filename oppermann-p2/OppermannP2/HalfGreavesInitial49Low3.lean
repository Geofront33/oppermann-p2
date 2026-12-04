import OppermannP2.HalfGreavesInitial49Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 15105117242 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 290081389226 :=
  @joinLow rowCost 1152 0 768 64 274976271984 15105117242 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 14503024642 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 304584413868 :=
  @joinLow rowCost 1152 0 832 64 290081389226 14503024642 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 14029825764 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 318614239632 :=
  @joinLow rowCost 1152 0 896 64 304584413868 14029825764 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 13505806274 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 332120045906 :=
  @joinLow rowCost 1152 0 960 64 318614239632 13505806274 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial49
