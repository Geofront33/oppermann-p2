import OppermannP2.HalfGreavesInitial54Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 12610419752 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 345547072125 :=
  @joinLow rowCost 1152 0 1024 64 332936652373 12610419752 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 12162972358 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 357710044483 :=
  @joinLow rowCost 1152 0 1088 64 345547072125 12162972358 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 11759485417 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 369469529900 :=
  @joinLow rowCost 1152 0 1152 64 357710044483 11759485417 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 11353009624 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 380822539524 :=
  @joinLow rowCost 1152 0 1216 64 369469529900 11353009624 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial54
