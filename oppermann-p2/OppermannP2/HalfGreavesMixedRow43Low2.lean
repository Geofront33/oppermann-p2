import OppermannP2.HalfGreavesMixedRow43Low1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11846993296 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 141581271573 :=
  @joinLow rowCost 1536 0 512 64 129734278277 11846993296 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11117283355 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 152698554928 :=
  @joinLow rowCost 1536 0 576 64 141581271573 11117283355 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10472110589 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 163170665517 :=
  @joinLow rowCost 1536 0 640 64 152698554928 10472110589 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9898610314 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173069275831 :=
  @joinLow rowCost 1536 0 704 64 163170665517 9898610314 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
