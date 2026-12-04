import OppermannP2.HalfGreavesPilotLow4

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low1280 : lowPart 1280 64 = 10940238869 := by decide +kernel

theorem throughLow1344 : lowPart 0 1344 = 392151667036 :=
  @joinLow 0 1280 64 381211428167 10940238869 throughLow1280 low1280


set_option maxHeartbeats 0 in
private theorem low1344 : lowPart 1344 64 = 10586233572 := by decide +kernel

theorem throughLow1408 : lowPart 0 1408 = 402737900608 :=
  @joinLow 0 1344 64 392151667036 10586233572 throughLow1344 low1344


set_option maxHeartbeats 0 in
private theorem low1408 : lowPart 1408 64 = 10261401157 := by decide +kernel

theorem throughLow1472 : lowPart 0 1472 = 412999301765 :=
  @joinLow 0 1408 64 402737900608 10261401157 throughLow1408 low1408


set_option maxHeartbeats 0 in
private theorem low1472 : lowPart 1472 64 = 9934125665 := by decide +kernel

theorem throughLow1536 : lowPart 0 1536 = 422933427430 :=
  @joinLow 0 1472 64 412999301765 9934125665 throughLow1472 low1472


end OppermannP2.HalfGreaves.Pilot
