import OppermannP2.HalfGreavesInitial46Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 15655521253 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 290757071897 :=
  @joinLow rowCost 1152 0 768 64 275101550644 15655521253 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 15053076885 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 305810148782 :=
  @joinLow rowCost 1152 0 832 64 290757071897 15053076885 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 14563430114 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 320373578896 :=
  @joinLow rowCost 1152 0 896 64 305810148782 14563430114 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 14023104807 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 334396683703 :=
  @joinLow rowCost 1152 0 960 64 320373578896 14023104807 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial46
