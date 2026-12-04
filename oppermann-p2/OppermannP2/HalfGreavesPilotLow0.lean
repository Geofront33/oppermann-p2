import OppermannP2.HalfGreavesPilotArithmetic

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low0 : lowPart 0 64 = 32962853396 := by decide +kernel

theorem throughLow64 : lowPart 0 64 = 32962853396 := low0


set_option maxHeartbeats 0 in
private theorem low64 : lowPart 64 64 = 32880453650 := by decide +kernel

theorem throughLow128 : lowPart 0 128 = 65843307046 :=
  @joinLow 0 64 64 32962853396 32880453650 throughLow64 low64


set_option maxHeartbeats 0 in
private theorem low128 : lowPart 128 64 = 29934069082 := by decide +kernel

theorem throughLow192 : lowPart 0 192 = 95777376128 :=
  @joinLow 0 128 64 65843307046 29934069082 throughLow128 low128


set_option maxHeartbeats 0 in
private theorem low192 : lowPart 192 64 = 29429650383 := by decide +kernel

theorem throughLow256 : lowPart 0 256 = 125207026511 :=
  @joinLow 0 192 64 95777376128 29429650383 throughLow192 low192


end OppermannP2.HalfGreaves.Pilot
