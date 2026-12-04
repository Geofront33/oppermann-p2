import OppermannP2.HalfGreavesPilotLow5

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low1536 : lowPart 1536 64 = 9661650684 := by decide +kernel

theorem throughLow1600 : lowPart 0 1600 = 432595078114 :=
  @joinLow 0 1536 64 422933427430 9661650684 throughLow1536 low1536


set_option maxHeartbeats 0 in
private theorem low1600 : lowPart 1600 64 = 9383925870 := by decide +kernel

theorem throughLow1664 : lowPart 0 1664 = 441979003984 :=
  @joinLow 0 1600 64 432595078114 9383925870 throughLow1600 low1600


end OppermannP2.HalfGreaves.Pilot
