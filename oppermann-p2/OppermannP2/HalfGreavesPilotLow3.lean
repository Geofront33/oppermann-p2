import OppermannP2.HalfGreavesPilotLow2

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low768 : lowPart 768 64 = 14718549876 := by decide +kernel

theorem throughLow832 : lowPart 0 832 = 292773308836 :=
  @joinLow 0 768 64 278054758960 14718549876 throughLow768 low768


set_option maxHeartbeats 0 in
private theorem low832 : lowPart 832 64 = 14092684515 := by decide +kernel

theorem throughLow896 : lowPart 0 896 = 306865993351 :=
  @joinLow 0 832 64 292773308836 14092684515 throughLow832 low832


set_option maxHeartbeats 0 in
private theorem low896 : lowPart 896 64 = 13589059244 := by decide +kernel

theorem throughLow960 : lowPart 0 960 = 320455052595 :=
  @joinLow 0 896 64 306865993351 13589059244 throughLow896 low896


set_option maxHeartbeats 0 in
private theorem low960 : lowPart 960 64 = 13033156763 := by decide +kernel

theorem throughLow1024 : lowPart 0 1024 = 333488209358 :=
  @joinLow 0 960 64 320455052595 13033156763 throughLow960 low960


end OppermannP2.HalfGreaves.Pilot
