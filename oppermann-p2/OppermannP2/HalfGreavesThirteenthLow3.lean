import OppermannP2.HalfGreavesThirteenthLow2

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 10054625068 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182007473383 :=
  @joinLow rowCost 1536 0 768 64 171952848315 10054625068 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 9716295956 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191723769339 :=
  @joinLow rowCost 1536 0 832 64 182007473383 9716295956 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 9385905357 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 201109674696 :=
  @joinLow rowCost 1536 0 896 64 191723769339 9385905357 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 9094166433 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 210203841129 :=
  @joinLow rowCost 1536 0 960 64 201109674696 9094166433 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Thirteenth
