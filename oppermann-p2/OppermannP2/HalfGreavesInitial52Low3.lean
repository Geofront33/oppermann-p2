import OppermannP2.HalfGreavesInitial52Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 14833834468 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 291023804734 :=
  @joinLow rowCost 1152 0 768 64 276189970266 14833834468 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 14215636984 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 305239441718 :=
  @joinLow rowCost 1152 0 832 64 291023804734 14215636984 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 13721826579 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 318961268297 :=
  @joinLow rowCost 1152 0 896 64 305239441718 13721826579 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 13176070755 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 332137339052 :=
  @joinLow rowCost 1152 0 960 64 318961268297 13176070755 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial52
