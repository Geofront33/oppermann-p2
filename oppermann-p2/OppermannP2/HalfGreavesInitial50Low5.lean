import OppermannP2.HalfGreavesInitial50Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 11403191686 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 392623606909 :=
  @joinLow rowCost 1152 0 1280 64 381220415223 11403191686 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 11065456490 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 403689063399 :=
  @joinLow rowCost 1152 0 1344 64 392623606909 11065456490 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 10744343351 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 414433406750 :=
  @joinLow rowCost 1152 0 1408 64 403689063399 10744343351 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 10423990094 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 424857396844 :=
  @joinLow rowCost 1152 0 1472 64 414433406750 10423990094 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial50
