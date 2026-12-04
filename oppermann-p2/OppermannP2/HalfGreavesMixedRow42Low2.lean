import OppermannP2.HalfGreavesMixedRow42Low1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11829580476 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 141368876591 :=
  @joinLow rowCost 1536 0 512 64 129539296115 11829580476 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11101367293 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 152470243884 :=
  @joinLow rowCost 1536 0 576 64 141368876591 11101367293 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10457708511 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 162927952395 :=
  @joinLow rowCost 1536 0 640 64 152470243884 10457708511 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 9885786845 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 172813739240 :=
  @joinLow rowCost 1536 0 704 64 162927952395 9885786845 throughLow704 low704

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
