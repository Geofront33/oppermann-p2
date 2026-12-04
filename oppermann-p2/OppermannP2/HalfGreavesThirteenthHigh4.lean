import OppermannP2.HalfGreavesThirteenthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (279148271995, 59697726108) = (283273279414, 65266846752) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 2176 (0,0) = (283273279414, 65266846752) :=
  @joinHigh rowCost 3584 128 2048 (0,0) (279148271995, 59697726108) (283273279414, 65266846752) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (283273279414, 65266846752) = (287031554573, 71028355549) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 2304 (0,0) = (287031554573, 71028355549) :=
  @joinHigh rowCost 3456 128 2176 (0,0) (283273279414, 65266846752) (287031554573, 71028355549) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (287031554573, 71028355549) = (290489766829, 76983041829) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 2432 (0,0) = (290489766829, 76983041829) :=
  @joinHigh rowCost 3328 128 2304 (0,0) (287031554573, 71028355549) (290489766829, 76983041829) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (290489766829, 76983041829) = (293605306182, 83132291954) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 2560 (0,0) = (293605306182, 83132291954) :=
  @joinHigh rowCost 3200 128 2432 (0,0) (290489766829, 76983041829) (293605306182, 83132291954) throughHigh3328 high3200

end OppermannP2.HalfGreaves.Reduced.Thirteenth
