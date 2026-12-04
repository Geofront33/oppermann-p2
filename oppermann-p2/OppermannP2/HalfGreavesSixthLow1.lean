import OppermannP2.HalfGreavesSixthLow0

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 24261732735 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 151756119153 :=
  @joinLow rowCost 1152 0 256 64 127494386418 24261732735 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22680835033 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 174436954186 :=
  @joinLow rowCost 1152 0 320 64 151756119153 22680835033 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 21355972155 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 195792926341 :=
  @joinLow rowCost 1152 0 384 64 174436954186 21355972155 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20500830524 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 216293756865 :=
  @joinLow rowCost 1152 0 448 64 195792926341 20500830524 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Sixth
