import OppermannP2.HalfGreavesSecondLow1

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low512 : lowPart secondCost 1152 512 64 = 17393686989 := by decide +kernel
theorem throughLow576 : lowPart secondCost 1152 0 576 = 230818708638 :=
  @joinLow secondCost 1152 0 512 64 213425021649 17393686989 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart secondCost 1152 576 64 = 16875999190 := by decide +kernel
theorem throughLow640 : lowPart secondCost 1152 0 640 = 247694707828 :=
  @joinLow secondCost 1152 0 576 64 230818708638 16875999190 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart secondCost 1152 640 64 = 15932743734 := by decide +kernel
theorem throughLow704 : lowPart secondCost 1152 0 704 = 263627451562 :=
  @joinLow secondCost 1152 0 640 64 247694707828 15932743734 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart secondCost 1152 704 64 = 15128829427 := by decide +kernel
theorem throughLow768 : lowPart secondCost 1152 0 768 = 278756280989 :=
  @joinLow secondCost 1152 0 704 64 263627451562 15128829427 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Second
