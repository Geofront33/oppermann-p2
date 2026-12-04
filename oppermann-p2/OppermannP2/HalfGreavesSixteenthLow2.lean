import OppermannP2.HalfGreavesSixteenthLow1

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11561963520 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 140680592178 :=
  @joinLow rowCost 1536 0 512 64 129118628658 11561963520 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11105188039 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 151785780217 :=
  @joinLow rowCost 1536 0 576 64 140680592178 11105188039 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10695236817 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 162481017034 :=
  @joinLow rowCost 1536 0 640 64 151785780217 10695236817 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 10325579361 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 172806596395 :=
  @joinLow rowCost 1536 0 704 64 162481017034 10325579361 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Sixteenth
