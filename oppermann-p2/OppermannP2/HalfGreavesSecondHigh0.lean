import OppermannP2.HalfGreavesSecondData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc secondCost 4224 128 (0, 0) = (161384109710, 1862143597) := by decide +kernel
theorem throughHigh4224 : highAcc secondCost 4224 128 (0,0) = (161384109710, 1862143597) := high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc secondCost 4096 128 (161384109710, 1862143597) = (171304196048, 4978896701) := by decide +kernel
theorem throughHigh4096 : highAcc secondCost 4096 256 (0,0) = (171304196048, 4978896701) :=
  @joinHigh secondCost 4096 128 128 (0,0) (161384109710, 1862143597) (171304196048, 4978896701) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc secondCost 3968 128 (171304196048, 4978896701) = (188163111515, 8360354769) := by decide +kernel
theorem throughHigh3968 : highAcc secondCost 3968 384 (0,0) = (188163111515, 8360354769) :=
  @joinHigh secondCost 3968 128 256 (0,0) (171304196048, 4978896701) (188163111515, 8360354769) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc secondCost 3840 128 (188163111515, 8360354769) = (219794126854, 12212636015) := by decide +kernel
theorem throughHigh3840 : highAcc secondCost 3840 512 (0,0) = (219794126854, 12212636015) :=
  @joinHigh secondCost 3840 128 384 (0,0) (188163111515, 8360354769) (219794126854, 12212636015) throughHigh3968 high3840

end OppermannP2.HalfGreaves.Reduced.Second
