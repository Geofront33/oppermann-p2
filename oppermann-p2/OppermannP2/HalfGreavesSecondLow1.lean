import OppermannP2.HalfGreavesSecondLow0

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low256 : lowPart secondCost 1152 256 64 = 23992287825 := by decide +kernel
theorem throughLow320 : lowPart secondCost 1152 0 320 = 149686536533 :=
  @joinLow secondCost 1152 0 256 64 125694248708 23992287825 throughLow256 low256

set_option maxHeartbeats 0 in
private theorem low320 : lowPart secondCost 1152 320 64 = 22413981355 := by decide +kernel
theorem throughLow384 : lowPart secondCost 1152 0 384 = 172100517888 :=
  @joinLow secondCost 1152 0 320 64 149686536533 22413981355 throughLow320 low320

set_option maxHeartbeats 0 in
private theorem low384 : lowPart secondCost 1152 384 64 = 21090875186 := by decide +kernel
theorem throughLow448 : lowPart secondCost 1152 0 448 = 193191393074 :=
  @joinLow secondCost 1152 0 384 64 172100517888 21090875186 throughLow384 low384

set_option maxHeartbeats 0 in
private theorem low448 : lowPart secondCost 1152 448 64 = 20233628575 := by decide +kernel
theorem throughLow512 : lowPart secondCost 1152 0 512 = 213425021649 :=
  @joinLow secondCost 1152 0 448 64 193191393074 20233628575 throughLow448 low448

end OppermannP2.HalfGreaves.Reduced.Second
