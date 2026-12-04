import OppermannP2.HalfGreavesEleventhData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (0, 0) = (139038617597, 1379995056) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 128 (0,0) = (139038617597, 1379995056) :=
  high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (139038617597, 1379995056) = (147585153519, 3684557286) := by decide +kernel

theorem throughHigh5248 : highAcc rowCost 5248 256 (0,0) = (147585153519, 3684557286) :=
  @joinHigh rowCost 5248 128 128 (0,0) (139038617597, 1379995056) (147585153519, 3684557286) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (147585153519, 3684557286) = (162109757613, 6178206964) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 384 (0,0) = (162109757613, 6178206964) :=
  @joinHigh rowCost 5120 128 256 (0,0) (147585153519, 3684557286) (162109757613, 6178206964) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (162109757613, 6178206964) = (189361093905, 9011245857) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 512 (0,0) = (189361093905, 9011245857) :=
  @joinHigh rowCost 4992 128 384 (0,0) (162109757613, 6178206964) (189361093905, 9011245857) throughHigh5120 high4992

end OppermannP2.HalfGreaves.Reduced.Eleventh
