import OppermannP2.HalfGreavesMixedRow41Low1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11811933983 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 141152390284 :=
  @joinLow rowCost 1536 0 512 64 129340456301 11811933983 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11085301161 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 152237691445 :=
  @joinLow rowCost 1536 0 576 64 141152390284 11085301161 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10443255358 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 162680946803 :=
  @joinLow rowCost 1536 0 640 64 152237691445 10443255358 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9873021866 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 172553968669 :=
  @joinLow rowCost 1536 0 704 64 162680946803 9873021866 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
