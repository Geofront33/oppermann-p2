import OppermannP2.HalfGreavesSeventeenthLow1

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11559287392 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 141017743948 :=
  @joinLow rowCost 1536 0 512 64 129458456556 11559287392 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11102018237 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 152119762185 :=
  @joinLow rowCost 1536 0 576 64 141017743948 11102018237 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10691480862 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 162811243047 :=
  @joinLow rowCost 1536 0 640 64 152119762185 10691480862 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 10321144242 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173132387289 :=
  @joinLow rowCost 1536 0 704 64 162811243047 10321144242 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Seventeenth
