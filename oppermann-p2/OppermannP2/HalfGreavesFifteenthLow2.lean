import OppermannP2.HalfGreavesFifteenthLow1

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11568484689 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 140348973597 :=
  @joinLow rowCost 1536 0 512 64 128780488908 11568484689 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11112299169 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 151461272766 :=
  @joinLow rowCost 1536 0 576 64 140348973597 11112299169 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10703045638 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 162164318404 :=
  @joinLow rowCost 1536 0 640 64 151461272766 10703045638 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 10334193143 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 172498511547 :=
  @joinLow rowCost 1536 0 704 64 162164318404 10334193143 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Fifteenth
