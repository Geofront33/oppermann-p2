import OppermannP2.HalfGreavesFourthLow2

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 13784570313 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 294007599385 :=
  @joinLow rowCost 1152 0 768 64 280223029072 13784570313 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 13224750377 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 307232349762 :=
  @joinLow rowCost 1152 0 832 64 294007599385 13224750377 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 12778483641 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 320010833403 :=
  @joinLow rowCost 1152 0 896 64 307232349762 12778483641 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 12281829432 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 332292662835 :=
  @joinLow rowCost 1152 0 960 64 320010833403 12281829432 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Fourth
