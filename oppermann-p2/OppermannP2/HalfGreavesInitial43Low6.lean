import OppermannP2.HalfGreavesInitial43Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 10933230534 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 450376150403 :=
  @joinLow rowCost 1152 0 1536 64 439442919869 10933230534 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 10639906688 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 461016057091 :=
  @joinLow rowCost 1152 0 1600 64 450376150403 10639906688 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial43
