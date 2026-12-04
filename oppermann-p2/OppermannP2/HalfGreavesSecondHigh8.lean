import OppermannP2.HalfGreavesSecondHigh7

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high128 : highAcc secondCost 128 128 (396016542930, 276982200834) = (400268014448, 293924153592) := by decide +kernel
theorem throughHigh128 : highAcc secondCost 128 4224 (0,0) = (400268014448, 293924153592) :=
  @joinHigh secondCost 128 128 4096 (0,0) (396016542930, 276982200834) (400268014448, 293924153592) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc secondCost 0 128 (400268014448, 293924153592) = (404367507011, 311790645567) := by decide +kernel
theorem throughHigh0 : highAcc secondCost 0 4352 (0,0) = (404367507011, 311790645567) :=
  @joinHigh secondCost 0 128 4224 (0,0) (400268014448, 293924153592) (404367507011, 311790645567) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Second
