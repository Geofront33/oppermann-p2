import OppermannP2.HalfGreavesRow38High13

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (260593193842, 209864643747) = (261556099118, 217219953836) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 7296 (0,0) = (261556099118, 217219953836) :=
  @joinHigh rowCost 1664 128 7168 (0,0) (260593193842, 209864643747) (261556099118, 217219953836) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (261556099118, 217219953836) = (262699997373, 224819200759) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 7424 (0,0) = (262699997373, 224819200759) :=
  @joinHigh rowCost 1536 128 7296 (0,0) (261556099118, 217219953836) (262699997373, 224819200759) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (262699997373, 224819200759) = (264010381381, 232682130004) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 7552 (0,0) = (264010381381, 232682130004) :=
  @joinHigh rowCost 1408 128 7424 (0,0) (262699997373, 224819200759) (264010381381, 232682130004) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (264010381381, 232682130004) = (265474197965, 240829888197) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 7680 (0,0) = (265474197965, 240829888197) :=
  @joinHigh rowCost 1280 128 7552 (0,0) (264010381381, 232682130004) (265474197965, 240829888197) throughHigh1408 high1280

end OppermannP2.HalfGreaves.MixedPhysical.Row38
