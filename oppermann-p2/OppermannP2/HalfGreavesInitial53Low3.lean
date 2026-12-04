import OppermannP2.HalfGreavesInitial53Low2

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 14781911520 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 291542668491 :=
  @joinLow rowCost 1152 0 768 64 276760756971 14781911520 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 14160750415 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 305703418906 :=
  @joinLow rowCost 1152 0 832 64 291542668491 14160750415 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 13662921555 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 319366340461 :=
  @joinLow rowCost 1152 0 896 64 305703418906 13662921555 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 13112904975 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 332479245436 :=
  @joinLow rowCost 1152 0 960 64 319366340461 13112904975 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Initial53
