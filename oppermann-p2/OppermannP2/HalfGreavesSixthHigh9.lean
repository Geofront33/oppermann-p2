import OppermannP2.HalfGreavesSixthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (380665590713, 289442018235) = (383445814352, 305699681763) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 4736 (0,0) = (383445814352, 305699681763) :=
  @joinHigh rowCost 128 128 4608 (0,0) (380665590713, 289442018235) (383445814352, 305699681763) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (383445814352, 305699681763) = (385761429897, 322783755245) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 4864 (0,0) = (385761429897, 322783755245) :=
  @joinHigh rowCost 0 128 4736 (0,0) (383445814352, 305699681763) (385761429897, 322783755245) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Sixth
