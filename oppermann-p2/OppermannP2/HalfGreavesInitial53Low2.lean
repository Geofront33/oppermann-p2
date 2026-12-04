import OppermannP2.HalfGreavesInitial53Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17452265662 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 228620933744 :=
  @joinLow rowCost 1152 0 512 64 211168668082 17452265662 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 16939277422 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 245560211166 :=
  @joinLow rowCost 1152 0 576 64 228620933744 16939277422 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 15999798772 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 261560009938 :=
  @joinLow rowCost 1152 0 640 64 245560211166 15999798772 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15200747033 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 276760756971 :=
  @joinLow rowCost 1152 0 704 64 261560009938 15200747033 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial53
