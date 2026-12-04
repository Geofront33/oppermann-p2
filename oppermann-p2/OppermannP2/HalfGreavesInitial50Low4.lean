import OppermannP2.HalfGreavesInitial50Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 12923213855 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 344841245613 :=
  @joinLow rowCost 1152 0 1024 64 331918031758 12923213855 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 12501162761 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 357342408374 :=
  @joinLow rowCost 1152 0 1088 64 344841245613 12501162761 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 12126623828 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 369469032202 :=
  @joinLow rowCost 1152 0 1152 64 357342408374 12126623828 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 11751383021 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 381220415223 :=
  @joinLow rowCost 1152 0 1216 64 369469032202 11751383021 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial50
