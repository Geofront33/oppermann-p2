import OppermannP2.HalfGreavesSixthHigh7

namespace OppermannP2.HalfGreaves.Reduced.Sixth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (369615440068, 231535911734) = (373473836709, 245047360621) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 4224 (0,0) = (373473836709, 245047360621) :=
  @joinHigh rowCost 640 128 4096 (0,0) (369615440068, 231535911734) (373473836709, 245047360621) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (373473836709, 245047360621) = (375292919068, 259167247473) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 4352 (0,0) = (375292919068, 259167247473) :=
  @joinHigh rowCost 512 128 4224 (0,0) (373473836709, 245047360621) (375292919068, 259167247473) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (375292919068, 259167247473) = (378616784287, 273948967154) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 4480 (0,0) = (378616784287, 273948967154) :=
  @joinHigh rowCost 384 128 4352 (0,0) (375292919068, 259167247473) (378616784287, 273948967154) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (378616784287, 273948967154) = (380665590713, 289442018235) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 4608 (0,0) = (380665590713, 289442018235) :=
  @joinHigh rowCost 256 128 4480 (0,0) (378616784287, 273948967154) (380665590713, 289442018235) throughHigh384 high256

end OppermannP2.HalfGreaves.Reduced.Sixth
