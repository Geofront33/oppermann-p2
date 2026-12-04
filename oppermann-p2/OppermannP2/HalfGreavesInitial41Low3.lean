import OppermannP2.HalfGreavesInitial41Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 16744460409 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 295924535325 :=
  @joinLow rowCost 1152 0 768 64 279180074916 16744460409 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 16062627194 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 311987162519 :=
  @joinLow rowCost 1152 0 832 64 295924535325 16062627194 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 15532612748 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 327519775267 :=
  @joinLow rowCost 1152 0 896 64 311987162519 15532612748 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 14956175712 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 342475950979 :=
  @joinLow rowCost 1152 0 960 64 327519775267 14956175712 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial41
