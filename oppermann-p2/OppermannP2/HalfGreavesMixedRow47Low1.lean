import OppermannP2.HalfGreavesMixedRow47Low0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow47

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9407649941 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182972739202 :=
  @joinLow rowCost 1536 0 768 64 173565089261 9407649941 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 8912079840 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191884819042 :=
  @joinLow rowCost 1536 0 832 64 182972739202 8912079840 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8447245420 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200332064462 :=
  @joinLow rowCost 1536 0 896 64 191884819042 8447245420 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8038327903 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 208370392365 :=
  @joinLow rowCost 1536 0 960 64 200332064462 8038327903 throughLow960 low960

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7667742806 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 216038135171 :=
  @joinLow rowCost 1536 0 1024 64 208370392365 7667742806 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7310253543 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 223348388714 :=
  @joinLow rowCost 1536 0 1088 64 216038135171 7310253543 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6988442722 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 230336831436 :=
  @joinLow rowCost 1536 0 1152 64 223348388714 6988442722 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6694675385 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 237031506821 :=
  @joinLow rowCost 1536 0 1216 64 230336831436 6694675385 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow47
