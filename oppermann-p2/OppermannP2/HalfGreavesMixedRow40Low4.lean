import OppermannP2.HalfGreavesMixedRow40Low3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 7653379773 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 214589007631 :=
  @joinLow rowCost 1536 0 1024 64 206935627858 7653379773 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 7306981112 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 221895988743 :=
  @joinLow rowCost 1536 0 1088 64 214589007631 7306981112 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 6996646538 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 228892635281 :=
  @joinLow rowCost 1536 0 1152 64 221895988743 6996646538 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 6714778204 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 235607413485 :=
  @joinLow rowCost 1536 0 1216 64 228892635281 6714778204 throughLow1216 low1216

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
