import OppermannP2.HalfGreavesInitial44Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 13893212491 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 350951630800 :=
  @joinLow rowCost 1152 0 1024 64 337058418309 13893212491 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 13453614771 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 364405245571 :=
  @joinLow rowCost 1152 0 1088 64 350951630800 13453614771 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 13053699631 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 377458945202 :=
  @joinLow rowCost 1152 0 1152 64 364405245571 13053699631 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 12607302583 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 390066247785 :=
  @joinLow rowCost 1152 0 1216 64 377458945202 12607302583 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial44
