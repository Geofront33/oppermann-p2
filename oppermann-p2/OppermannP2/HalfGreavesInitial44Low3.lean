import OppermannP2.HalfGreavesInitial44Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 16061414101 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 292258577312 :=
  @joinLow rowCost 1152 0 768 64 276197163211 16061414101 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 15463710778 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 307722288090 :=
  @joinLow rowCost 1152 0 832 64 292258577312 15463710778 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 14953855593 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 322676143683 :=
  @joinLow rowCost 1152 0 896 64 307722288090 14953855593 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 14382274626 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 337058418309 :=
  @joinLow rowCost 1152 0 960 64 322676143683 14382274626 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial44
