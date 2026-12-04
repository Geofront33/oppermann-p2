import OppermannP2.HalfGreavesInitial50Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23645421663 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 146187298167 :=
  @joinLow rowCost 1152 0 256 64 122541876504 23645421663 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22075866259 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 168263164426 :=
  @joinLow rowCost 1152 0 320 64 146187298167 22075866259 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20761195558 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 189024359984 :=
  @joinLow rowCost 1152 0 384 64 168263164426 20761195558 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 19907755123 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 208932115107 :=
  @joinLow rowCost 1152 0 448 64 189024359984 19907755123 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial50
