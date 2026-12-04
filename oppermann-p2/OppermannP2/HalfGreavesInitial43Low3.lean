import OppermannP2.HalfGreavesInitial43Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 16283050819 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 293252868077 :=
  @joinLow rowCost 1152 0 768 64 276969817258 16283050819 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 15636192871 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 308889060948 :=
  @joinLow rowCost 1152 0 832 64 293252868077 15636192871 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 15137301455 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 324026362403 :=
  @joinLow rowCost 1152 0 896 64 308889060948 15137301455 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 14587765199 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 338614127602 :=
  @joinLow rowCost 1152 0 960 64 324026362403 14587765199 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial43
