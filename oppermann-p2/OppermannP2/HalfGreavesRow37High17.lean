import OppermannP2.HalfGreavesRow37High16

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (287293653809, 331659274118) = (289909316155, 344492446592) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 8832 (0,0) = (289909316155, 344492446592) :=
  @joinHigh rowCost 0 128 8704 (0,0) (287293653809, 331659274118) (289909316155, 344492446592) throughHigh128 high0

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
