import OppermannP2.HalfGreavesInitial51High5

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (402582131499, 209078175459) = (406681577399, 224347387287) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 3200 (0,0) = (406681577399, 224347387287) :=
  @joinHigh rowCost 512 128 3072 (0,0) (402582131499, 209078175459) (406681577399, 224347387287) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (406681577399, 224347387287) = (412121061673, 240412365488) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 3328 (0,0) = (412121061673, 240412365488) :=
  @joinHigh rowCost 384 128 3200 (0,0) (406681577399, 224347387287) (412121061673, 240412365488) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (412121061673, 240412365488) = (415484166081, 257300581415) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 3456 (0,0) = (415484166081, 257300581415) :=
  @joinHigh rowCost 256 128 3328 (0,0) (412121061673, 240412365488) (415484166081, 257300581415) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (415484166081, 257300581415) = (420655259062, 275088815219) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 3584 (0,0) = (420655259062, 275088815219) :=
  @joinHigh rowCost 128 128 3456 (0,0) (415484166081, 257300581415) (420655259062, 275088815219) throughHigh256 high128

end OppermannP2.HalfGreaves.Reduced.Initial51
