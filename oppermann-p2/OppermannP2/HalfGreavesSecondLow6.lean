import OppermannP2.HalfGreavesSecondLow5

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low1536 : lowPart secondCost 1152 1536 64 = 9609795363 := by decide +kernel
theorem throughLow1600 : lowPart secondCost 1152 0 1600 = 432893240564 :=
  @joinLow secondCost 1152 0 1536 64 423283445201 9609795363 throughLow1536 low1536

set_option maxHeartbeats 0 in
private theorem low1600 : lowPart secondCost 1152 1600 64 = 9326168918 := by decide +kernel
theorem throughLow1664 : lowPart secondCost 1152 0 1664 = 442219409482 :=
  @joinLow secondCost 1152 0 1600 64 432893240564 9326168918 throughLow1600 low1600

end OppermannP2.HalfGreaves.Reduced.Second
