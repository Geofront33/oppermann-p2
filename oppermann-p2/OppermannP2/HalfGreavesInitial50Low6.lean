import OppermannP2.HalfGreavesInitial50Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 10147605781 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 435005002625 :=
  @joinLow rowCost 1152 0 1536 64 424857396844 10147605781 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 9882990399 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 444887993024 :=
  @joinLow rowCost 1152 0 1600 64 435005002625 9882990399 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial50
