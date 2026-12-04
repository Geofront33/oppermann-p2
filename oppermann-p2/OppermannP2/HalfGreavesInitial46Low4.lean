import OppermannP2.HalfGreavesInitial46Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 13562807407 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 347959491110 :=
  @joinLow rowCost 1152 0 1024 64 334396683703 13562807407 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 13142298573 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 361101789683 :=
  @joinLow rowCost 1152 0 1088 64 347959491110 13142298573 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 12729580242 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 373831369925 :=
  @joinLow rowCost 1152 0 1152 64 361101789683 12729580242 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 12309410408 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 386140780333 :=
  @joinLow rowCost 1152 0 1216 64 373831369925 12309410408 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial46
