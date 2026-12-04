import OppermannP2.HalfGreavesInitial50Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 14991298762 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 290267401903 :=
  @joinLow rowCost 1152 0 768 64 275276103141 14991298762 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 14382345292 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 304649747195 :=
  @joinLow rowCost 1152 0 832 64 290267401903 14382345292 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 13900892636 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 318550639831 :=
  @joinLow rowCost 1152 0 896 64 304649747195 13900892636 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 13367391927 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 331918031758 :=
  @joinLow rowCost 1152 0 960 64 318550639831 13367391927 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial50
