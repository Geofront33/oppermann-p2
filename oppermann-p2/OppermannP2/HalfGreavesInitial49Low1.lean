import OppermannP2.HalfGreavesInitial49Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 23607879759 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 145576834279 :=
  @joinLow rowCost 1152 0 256 64 121968954520 23607879759 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22040471288 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 167617305567 :=
  @joinLow rowCost 1152 0 320 64 145576834279 22040471288 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 20727992895 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 188345298462 :=
  @joinLow rowCost 1152 0 384 64 167617305567 20727992895 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 19876531786 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 208221830248 :=
  @joinLow rowCost 1152 0 448 64 188345298462 19876531786 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial49
