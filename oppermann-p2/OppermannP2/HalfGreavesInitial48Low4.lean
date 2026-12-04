import OppermannP2.HalfGreavesInitial48Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 13245112773 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 345845006874 :=
  @joinLow rowCost 1152 0 1024 64 332599894101 13245112773 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 12817586131 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 358662593005 :=
  @joinLow rowCost 1152 0 1088 64 345845006874 12817586131 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 12420707672 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 371083300677 :=
  @joinLow rowCost 1152 0 1152 64 358662593005 12420707672 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 12024750463 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 383108051140 :=
  @joinLow rowCost 1152 0 1216 64 371083300677 12024750463 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial48
