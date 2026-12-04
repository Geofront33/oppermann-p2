import OppermannP2.HalfGreavesInitial49Low5

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1536 : lowPart rowCost 1152 1536 64 = 10258893936 := by decide +kernel

theorem throughLow1600 : lowPart rowCost 1152 0 1600 = 436413713145 :=
  @joinLow rowCost 1152 0 1536 64 426154819209 10258893936 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart rowCost 1152 1600 64 = 9965436196 := by decide +kernel

theorem throughLow1664 : lowPart rowCost 1152 0 1664 = 446379149341 :=
  @joinLow rowCost 1152 0 1600 64 436413713145 9965436196 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Initial49
