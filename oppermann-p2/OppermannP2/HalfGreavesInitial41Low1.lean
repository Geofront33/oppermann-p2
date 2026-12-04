import OppermannP2.HalfGreavesInitial41Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23945960129 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 141551776025 :=
  @joinLow rowCost 1152 0 256 64 117605815896 23945960129 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22415004297 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 163966780322 :=
  @joinLow rowCost 1152 0 320 64 141551776025 22415004297 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 21145284910 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 185112065232 :=
  @joinLow rowCost 1152 0 384 64 163966780322 21145284910 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20353303397 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 205465368629 :=
  @joinLow rowCost 1152 0 448 64 185112065232 20353303397 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial41
