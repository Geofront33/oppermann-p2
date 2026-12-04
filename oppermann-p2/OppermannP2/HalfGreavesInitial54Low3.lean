import OppermannP2.HalfGreavesInitial54Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 14744193674 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 292130514815 :=
  @joinLow rowCost 1152 0 768 64 277386321141 14744193674 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 14120469300 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 306250984115 :=
  @joinLow rowCost 1152 0 832 64 292130514815 14120469300 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 13619416339 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 319870400454 :=
  @joinLow rowCost 1152 0 896 64 306250984115 13619416339 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 13066251919 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 332936652373 :=
  @joinLow rowCost 1152 0 960 64 319870400454 13066251919 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial54
