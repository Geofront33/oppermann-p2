import OppermannP2.HalfGreavesInitial39Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 20113403712 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 227017351387 :=
  @joinLow rowCost 1152 0 512 64 206903947675 20113403712 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 19559240256 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 246576591643 :=
  @joinLow rowCost 1152 0 576 64 227017351387 19559240256 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 18527139048 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 265103730691 :=
  @joinLow rowCost 1152 0 640 64 246576591643 18527139048 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 17671125951 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 282774856642 :=
  @joinLow rowCost 1152 0 704 64 265103730691 17671125951 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial39
