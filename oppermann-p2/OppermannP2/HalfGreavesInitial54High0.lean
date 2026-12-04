import OppermannP2.HalfGreavesInitial54Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (0, 0) = (167361298959, 2003480724) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 128 (0,0) = (167361298959, 2003480724) :=
  high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (167361298959, 2003480724) = (177648795902, 5358824445) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 256 (0,0) = (177648795902, 5358824445) :=
  @joinHigh rowCost 3840 128 128 (0,0) (167361298959, 2003480724) (177648795902, 5358824445) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (177648795902, 5358824445) = (195132115646, 9001743314) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 384 (0,0) = (195132115646, 9001743314) :=
  @joinHigh rowCost 3712 128 256 (0,0) (177648795902, 5358824445) (195132115646, 9001743314) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (195132115646, 9001743314) = (227934650071, 13154981654) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 512 (0,0) = (227934650071, 13154981654) :=
  @joinHigh rowCost 3584 128 384 (0,0) (195132115646, 9001743314) (227934650071, 13154981654) throughHigh3712 high3584

end OppermannP2.HalfGreaves.Reduced.Initial54
