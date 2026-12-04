import OppermannP2.HalfGreavesInitial45Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (0, 0) = (200833558750, 2891857882) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 128 (0,0) = (200833558750, 2891857882) :=
  high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (200833558750, 2891857882) = (213178555082, 7751527265) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 256 (0,0) = (213178555082, 7751527265) :=
  @joinHigh rowCost 2688 128 128 (0,0) (200833558750, 2891857882) (213178555082, 7751527265) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (213178555082, 7751527265) = (234158538775, 13049091566) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 384 (0,0) = (234158538775, 13049091566) :=
  @joinHigh rowCost 2560 128 256 (0,0) (213178555082, 7751527265) (234158538775, 13049091566) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (234158538775, 13049091566) = (273521580085, 19114362069) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 512 (0,0) = (273521580085, 19114362069) :=
  @joinHigh rowCost 2432 128 384 (0,0) (234158538775, 13049091566) (273521580085, 19114362069) throughHigh2560 high2432

end OppermannP2.HalfGreaves.Reduced.Initial45
