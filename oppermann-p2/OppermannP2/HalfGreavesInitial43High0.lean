import OppermannP2.HalfGreavesInitial43Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (0, 0) = (210174654506, 3169223564) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 128 (0,0) = (210174654506, 3169223564) :=
  high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (210174654506, 3169223564) = (223093836714, 8500084103) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 256 (0,0) = (223093836714, 8500084103) :=
  @joinHigh rowCost 2432 128 128 (0,0) (210174654506, 3169223564) (223093836714, 8500084103) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (223093836714, 8500084103) = (245049633601, 14317928561) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 384 (0,0) = (245049633601, 14317928561) :=
  @joinHigh rowCost 2304 128 256 (0,0) (223093836714, 8500084103) (245049633601, 14317928561) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (245049633601, 14317928561) = (286243514043, 20986863795) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 512 (0,0) = (286243514043, 20986863795) :=
  @joinHigh rowCost 2176 128 384 (0,0) (245049633601, 14317928561) (286243514043, 20986863795) throughHigh2304 high2176

end OppermannP2.HalfGreaves.Reduced.Initial43
