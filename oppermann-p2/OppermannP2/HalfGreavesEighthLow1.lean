import OppermannP2.HalfGreavesEighthLow0

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low256 : lowPart rowCost 1536 256 64 = 14556960535 := by decide +kernel

theorem throughLow320 : lowPart rowCost 1536 0 320 = 86561382592 :=
  @joinLow rowCost 1536 0 256 64 72004422057 14556960535 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart rowCost 1536 320 64 = 13835614155 := by decide +kernel

theorem throughLow384 : lowPart rowCost 1536 0 384 = 100396996747 :=
  @joinLow rowCost 1536 0 320 64 86561382592 13835614155 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart rowCost 1536 384 64 = 13415676224 := by decide +kernel

theorem throughLow448 : lowPart rowCost 1536 0 448 = 113812672971 :=
  @joinLow rowCost 1536 0 384 64 100396996747 13415676224 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart rowCost 1536 448 64 = 12855527777 := by decide +kernel

theorem throughLow512 : lowPart rowCost 1536 0 512 = 126668200748 :=
  @joinLow rowCost 1536 0 448 64 113812672971 12855527777 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Eighth
