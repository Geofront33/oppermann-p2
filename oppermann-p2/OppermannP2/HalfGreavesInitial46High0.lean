import OppermannP2.HalfGreavesInitial46Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (0, 0) = (196467611821, 2766635042) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 128 (0,0) = (196467611821, 2766635042) :=
  high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (196467611821, 2766635042) = (208544238667, 7413800919) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 256 (0,0) = (208544238667, 7413800919) :=
  @joinHigh rowCost 2816 128 128 (0,0) (196467611821, 2766635042) (208544238667, 7413800919) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (208544238667, 7413800919) = (229068135758, 12477022632) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 384 (0,0) = (229068135758, 12477022632) :=
  @joinHigh rowCost 2688 128 256 (0,0) (208544238667, 7413800919) (229068135758, 12477022632) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (229068135758, 12477022632) = (267575458779, 18270760260) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 512 (0,0) = (267575458779, 18270760260) :=
  @joinHigh rowCost 2560 128 384 (0,0) (229068135758, 12477022632) (267575458779, 18270760260) throughHigh2688 high2560

end OppermannP2.HalfGreaves.Reduced.Initial46
