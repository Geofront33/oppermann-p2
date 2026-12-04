import OppermannP2.HalfGreavesInitial42Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 19225248188 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 224486367306 :=
  @joinLow rowCost 1152 0 512 64 205261119118 19225248188 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 18764195327 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 243250562633 :=
  @joinLow rowCost 1152 0 576 64 224486367306 18764195327 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 17774559034 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 261025121667 :=
  @joinLow rowCost 1152 0 640 64 243250562633 17774559034 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 16933878772 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 277959000439 :=
  @joinLow rowCost 1152 0 704 64 261025121667 16933878772 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial42
