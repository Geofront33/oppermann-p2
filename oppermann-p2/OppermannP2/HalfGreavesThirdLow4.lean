import OppermannP2.HalfGreavesThirdLow3

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 12176714481 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 345191678764 :=
  @joinLow rowCost 1152 0 1024 64 333014964283 12176714481 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 11751719494 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 356943398258 :=
  @joinLow rowCost 1152 0 1088 64 345191678764 11751719494 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 11368105657 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 368311503915 :=
  @joinLow rowCost 1152 0 1152 64 356943398258 11368105657 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 10980591496 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 379292095411 :=
  @joinLow rowCost 1152 0 1216 64 368311503915 10980591496 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Third
