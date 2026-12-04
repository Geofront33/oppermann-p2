import OppermannP2.HalfGreavesInitial45Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 15844293326 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 291435688380 :=
  @joinLow rowCost 1152 0 768 64 275591395054 15844293326 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 15232115734 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 306667804114 :=
  @joinLow rowCost 1152 0 832 64 291435688380 15232115734 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 14760794036 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 321428598150 :=
  @joinLow rowCost 1152 0 896 64 306667804114 14760794036 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 14231251205 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 335659849355 :=
  @joinLow rowCost 1152 0 960 64 321428598150 14231251205 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial45
