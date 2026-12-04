import OppermannP2.HalfGreavesThirdLow1

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17392042871 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 231554564413 :=
  @joinLow rowCost 1152 0 512 64 214162521542 17392042871 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 16873586595 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 248428151008 :=
  @joinLow rowCost 1152 0 576 64 231554564413 16873586595 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 15929325780 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 264357476788 :=
  @joinLow rowCost 1152 0 640 64 248428151008 15929325780 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15124249682 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 279481726470 :=
  @joinLow rowCost 1152 0 704 64 264357476788 15124249682 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Third
