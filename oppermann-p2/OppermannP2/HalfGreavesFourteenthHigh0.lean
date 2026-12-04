import OppermannP2.HalfGreavesFourteenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (0, 0) = (132904560938, 1260371666) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 128 (0,0) = (132904560938, 1260371666) :=
  high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (132904560938, 1260371666) = (141074043804, 3363868831) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 256 (0,0) = (141074043804, 3363868831) :=
  @joinHigh rowCost 5632 128 128 (0,0) (132904560938, 1260371666) (141074043804, 3363868831) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (141074043804, 3363868831) = (154957856542, 5638306637) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 384 (0,0) = (154957856542, 5638306637) :=
  @joinHigh rowCost 5504 128 256 (0,0) (141074043804, 3363868831) (154957856542, 5638306637) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (154957856542, 5638306637) = (181006927998, 8220363990) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 512 (0,0) = (181006927998, 8220363990) :=
  @joinHigh rowCost 5376 128 384 (0,0) (154957856542, 5638306637) (181006927998, 8220363990) throughHigh5504 high5376

end OppermannP2.HalfGreaves.Reduced.Fourteenth
