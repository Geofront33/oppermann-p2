import OppermannP2.HalfGreavesPilotLow3

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart 1024 64 = 12575058317 := by decide +kernel

theorem throughLow1088 : lowPart 0 1088 = 346063267675 :=
  @joinLow 0 1024 64 333488209358 12575058317 throughLow1024 low1024


set_option maxHeartbeats 0 in
private theorem low1088 : lowPart 1088 64 = 12124479830 := by decide +kernel

theorem throughLow1152 : lowPart 0 1152 = 358187747505 :=
  @joinLow 0 1088 64 346063267675 12124479830 throughLow1088 low1088


set_option maxHeartbeats 0 in
private theorem low1152 : lowPart 1152 64 = 11717195447 := by decide +kernel

theorem throughLow1216 : lowPart 0 1216 = 369904942952 :=
  @joinLow 0 1152 64 358187747505 11717195447 throughLow1152 low1152


set_option maxHeartbeats 0 in
private theorem low1216 : lowPart 1216 64 = 11306485215 := by decide +kernel

theorem throughLow1280 : lowPart 0 1280 = 381211428167 :=
  @joinLow 0 1216 64 369904942952 11306485215 throughLow1216 low1216


end OppermannP2.HalfGreaves.Pilot
