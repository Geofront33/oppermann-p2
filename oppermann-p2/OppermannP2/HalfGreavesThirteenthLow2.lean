import OppermannP2.HalfGreavesThirteenthLow1

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11595410505 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 139712338060 :=
  @joinLow rowCost 1536 0 512 64 128116927555 11595410505 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11140746766 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150853084826 :=
  @joinLow rowCost 1536 0 576 64 139712338060 11140746766 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10733278954 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 161586363780 :=
  @joinLow rowCost 1536 0 640 64 150853084826 10733278954 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 10366484535 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 171952848315 :=
  @joinLow rowCost 1536 0 704 64 161586363780 10366484535 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Thirteenth
