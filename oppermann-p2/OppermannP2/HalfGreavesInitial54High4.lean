import OppermannP2.HalfGreavesInitial54High3

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (346350633772, 95858541144) = (351468698532, 105164361147) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 2176 (0,0) = (351468698532, 105164361147) :=
  @joinHigh rowCost 1920 128 2048 (0,0) (346350633772, 95858541144) (351468698532, 105164361147) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (351468698532, 105164361147) = (356131743636, 114859580720) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 2304 (0,0) = (356131743636, 114859580720) :=
  @joinHigh rowCost 1792 128 2176 (0,0) (351468698532, 105164361147) (356131743636, 114859580720) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (356131743636, 114859580720) = (360422488473, 124954033113) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 2432 (0,0) = (360422488473, 124954033113) :=
  @joinHigh rowCost 1664 128 2304 (0,0) (356131743636, 114859580720) (360422488473, 124954033113) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (360422488473, 124954033113) = (364288065078, 135459336517) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 2560 (0,0) = (364288065078, 135459336517) :=
  @joinHigh rowCost 1536 128 2432 (0,0) (360422488473, 124954033113) (364288065078, 135459336517) throughHigh1664 high1536

end OppermannP2.HalfGreaves.Reduced.Initial54
