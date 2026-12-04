import OppermannP2.HalfGreavesMixedRow40Low1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11794067320 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 140931747347 :=
  @joinLow rowCost 1536 0 512 64 129137680027 11794067320 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11069108403 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 152000855750 :=
  @joinLow rowCost 1536 0 576 64 140931747347 11069108403 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10428785523 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 162429641273 :=
  @joinLow rowCost 1536 0 640 64 152000855750 10428785523 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9860356650 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 172289997923 :=
  @joinLow rowCost 1536 0 704 64 162429641273 9860356650 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
