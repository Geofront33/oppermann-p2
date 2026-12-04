import OppermannP2.HalfGreavesInitial47High2

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (367267073770, 84363203306) = (375933703315, 95134879579) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 1664 (0,0) = (375933703315, 95134879579) :=
  @joinHigh rowCost 1536 128 1536 (0,0) (367267073770, 84363203306) (375933703315, 95134879579) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (375933703315, 95134879579) = (384300574615, 106487527393) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 1792 (0,0) = (384300574615, 106487527393) :=
  @joinHigh rowCost 1408 128 1664 (0,0) (375933703315, 95134879579) (384300574615, 106487527393) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (384300574615, 106487527393) = (391370117192, 118421637531) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 1920 (0,0) = (391370117192, 118421637531) :=
  @joinHigh rowCost 1280 128 1792 (0,0) (384300574615, 106487527393) (391370117192, 118421637531) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (391370117192, 118421637531) = (397934770717, 130956311825) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 2048 (0,0) = (397934770717, 130956311825) :=
  @joinHigh rowCost 1152 128 1920 (0,0) (391370117192, 118421637531) (397934770717, 130956311825) throughHigh1280 high1152

end OppermannP2.HalfGreaves.Reduced.Initial47
