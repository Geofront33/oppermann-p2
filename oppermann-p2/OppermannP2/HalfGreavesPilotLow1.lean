import OppermannP2.HalfGreavesPilotLow0

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low256 : lowPart 256 64 = 23926026276 := by decide +kernel

theorem throughLow320 : lowPart 0 320 = 149133052787 :=
  @joinLow 0 256 64 125207026511 23926026276 throughLow256 low256


set_option maxHeartbeats 0 in
private theorem low320 : lowPart 320 64 = 22348732443 := by decide +kernel

theorem throughLow384 : lowPart 0 384 = 171481785230 :=
  @joinLow 0 320 64 149133052787 22348732443 throughLow320 low320


set_option maxHeartbeats 0 in
private theorem low384 : lowPart 384 64 = 21026694902 := by decide +kernel

theorem throughLow448 : lowPart 0 448 = 192508480132 :=
  @joinLow 0 384 64 171481785230 21026694902 throughLow384 low384


set_option maxHeartbeats 0 in
private theorem low448 : lowPart 448 64 = 20169434178 := by decide +kernel

theorem throughLow512 : lowPart 0 512 = 212677914310 :=
  @joinLow 0 448 64 192508480132 20169434178 throughLow448 low448


end OppermannP2.HalfGreaves.Pilot
