import OppermannP2.HalfGreavesPilotLow1

namespace OppermannP2.HalfGreaves.Pilot

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low512 : lowPart 512 64 = 17403371445 := by decide +kernel

theorem throughLow576 : lowPart 0 576 = 230081285755 :=
  @joinLow 0 512 64 212677914310 17403371445 throughLow512 low512


set_option maxHeartbeats 0 in
private theorem low576 : lowPart 576 64 = 16886815794 := by decide +kernel

theorem throughLow640 : lowPart 0 640 = 246968101549 :=
  @joinLow 0 576 64 230081285755 16886815794 throughLow576 low576


set_option maxHeartbeats 0 in
private theorem low640 : lowPart 640 64 = 15944609377 := by decide +kernel

theorem throughLow704 : lowPart 0 704 = 262912710926 :=
  @joinLow 0 640 64 246968101549 15944609377 throughLow640 low640


set_option maxHeartbeats 0 in
private theorem low704 : lowPart 704 64 = 15142048034 := by decide +kernel

theorem throughLow768 : lowPart 0 768 = 278054758960 :=
  @joinLow 0 704 64 262912710926 15142048034 throughLow704 low704


end OppermannP2.HalfGreaves.Pilot
