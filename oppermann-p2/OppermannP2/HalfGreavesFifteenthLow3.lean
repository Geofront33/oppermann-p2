import OppermannP2.HalfGreavesFifteenthLow2

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9770327392 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182268838939 :=
  @joinLow rowCost 1536 0 768 64 172498511547 9770327392 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 9447042921 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191715881860 :=
  @joinLow rowCost 1536 0 832 64 182268838939 9447042921 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 9131155101 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200847036961 :=
  @joinLow rowCost 1536 0 896 64 191715881860 9131155101 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8852565394 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 209699602355 :=
  @joinLow rowCost 1536 0 960 64 200847036961 8852565394 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Fifteenth
