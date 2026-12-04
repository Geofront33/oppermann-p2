import OppermannP2.HalfGreavesInitial40Low4

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1280 : lowPart rowCost 1152 1280 64 = 12843159943 := by decide +kernel

theorem throughLow1344 : lowPart rowCost 1152 0 1344 = 413479992433 :=
  @joinLow rowCost 1152 0 1280 64 400636832490 12843159943 throughLow1280 low1280

set_option maxHeartbeats 0 in
private theorem low1344 : lowPart rowCost 1152 1344 64 = 12464058129 := by decide +kernel

theorem throughLow1408 : lowPart rowCost 1152 0 1408 = 425944050562 :=
  @joinLow rowCost 1152 0 1344 64 413479992433 12464058129 throughLow1344 low1344

set_option maxHeartbeats 0 in
private theorem low1408 : lowPart rowCost 1152 1408 64 = 12110244710 := by decide +kernel

theorem throughLow1472 : lowPart rowCost 1152 0 1472 = 438054295272 :=
  @joinLow rowCost 1152 0 1408 64 425944050562 12110244710 throughLow1408 low1408

set_option maxHeartbeats 0 in
private theorem low1472 : lowPart rowCost 1152 1472 64 = 11744954110 := by decide +kernel

theorem throughLow1536 : lowPart rowCost 1152 0 1536 = 449799249382 :=
  @joinLow rowCost 1152 0 1472 64 438054295272 11744954110 throughLow1472 low1472

end OppermannP2.HalfGreaves.Reduced.Initial40
