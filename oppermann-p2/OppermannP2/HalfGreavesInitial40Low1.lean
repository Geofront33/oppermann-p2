import OppermannP2.HalfGreavesInitial40Low0

namespace OppermannP2.HalfGreaves.Reduced.Initial40

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 24146588739 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 141372453384 :=
  @joinLow rowCost 1152 0 256 64 117225864645 24146588739 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22628549431 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 164001002815 :=
  @joinLow rowCost 1152 0 320 64 141372453384 22628549431 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 21374343037 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 185375345852 :=
  @joinLow rowCost 1152 0 384 64 164001002815 21374343037 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20603737316 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 205979083168 :=
  @joinLow rowCost 1152 0 448 64 185375345852 20603737316 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Initial40
