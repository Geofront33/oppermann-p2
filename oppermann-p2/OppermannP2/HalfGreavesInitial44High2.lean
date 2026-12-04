import OppermannP2.HalfGreavesInitial44High1

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (351648962689, 53786817104) = (360832108516, 63802357506) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 1152 (0,0) = (360832108516, 63802357506) :=
  @joinHigh rowCost 1664 128 1024 (0,0) (351648962689, 53786817104) (360832108516, 63802357506) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (360832108516, 63802357506) = (369778975581, 74380737055) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 1280 (0,0) = (369778975581, 74380737055) :=
  @joinHigh rowCost 1536 128 1152 (0,0) (360832108516, 63802357506) (369778975581, 74380737055) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (369778975581, 74380737055) = (381761183217, 85589510170) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 1408 (0,0) = (381761183217, 85589510170) :=
  @joinHigh rowCost 1408 128 1280 (0,0) (369778975581, 74380737055) (381761183217, 85589510170) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (381761183217, 85589510170) = (392308010618, 97493551696) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 1536 (0,0) = (392308010618, 97493551696) :=
  @joinHigh rowCost 1280 128 1408 (0,0) (381761183217, 85589510170) (392308010618, 97493551696) throughHigh1408 high1280

end OppermannP2.HalfGreaves.Reduced.Initial44
