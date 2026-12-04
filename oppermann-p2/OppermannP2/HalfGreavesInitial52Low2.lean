import OppermannP2.HalfGreavesInitial52Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17494870617 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 227908650661 :=
  @joinLow rowCost 1152 0 512 64 210413780044 17494870617 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 16984549453 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 244893200114 :=
  @joinLow rowCost 1152 0 576 64 227908650661 16984549453 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 16046775391 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 260939975505 :=
  @joinLow rowCost 1152 0 640 64 244893200114 16046775391 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15249994761 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 276189970266 :=
  @joinLow rowCost 1152 0 704 64 260939975505 15249994761 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial52
