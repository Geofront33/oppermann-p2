import OppermannP2.HalfGreavesThirdLow0

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1152 256 64 = 24059518160 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1152 0 320 = 150225716688 :=
  @joinLow rowCost 1152 0 256 64 126166198528 24059518160 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1152 320 64 = 22480332657 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1152 0 384 = 172706049345 :=
  @joinLow rowCost 1152 0 320 64 150225716688 22480332657 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1152 384 64 = 21156712931 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1152 0 448 = 193862762276 :=
  @joinLow rowCost 1152 0 384 64 172706049345 21156712931 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1152 448 64 = 20299759266 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1152 0 512 = 214162521542 :=
  @joinLow rowCost 1152 0 448 64 193862762276 20299759266 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Third
