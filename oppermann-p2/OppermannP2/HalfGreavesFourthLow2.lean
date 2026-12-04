import OppermannP2.HalfGreavesFourthLow1

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17397320868 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 232284346058 :=
  @joinLow rowCost 1152 0 512 64 214887025190 17397320868 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 16878365290 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 249162711348 :=
  @joinLow rowCost 1152 0 576 64 232284346058 16878365290 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 15933189715 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 265095901063 :=
  @joinLow rowCost 1152 0 640 64 249162711348 15933189715 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15127128009 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 280223029072 :=
  @joinLow rowCost 1152 0 704 64 265095901063 15127128009 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Fourth
