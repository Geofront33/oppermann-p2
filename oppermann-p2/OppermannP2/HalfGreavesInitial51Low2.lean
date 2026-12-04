import OppermannP2.HalfGreavesInitial51Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17552329053 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 227218164252 :=
  @joinLow rowCost 1152 0 512 64 209665835199 17552329053 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 17045378638 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 244263542890 :=
  @joinLow rowCost 1152 0 576 64 227218164252 17045378638 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 16109752082 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 260373294972 :=
  @joinLow rowCost 1152 0 640 64 244263542890 16109752082 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15315549315 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 275688844287 :=
  @joinLow rowCost 1152 0 704 64 260373294972 15315549315 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial51
