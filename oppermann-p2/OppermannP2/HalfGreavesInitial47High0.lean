import OppermannP2.HalfGreavesInitial47Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (0, 0) = (192287449867, 2649373311) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 128 (0,0) = (192287449867, 2649373311) :=
  high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (192287449867, 2649373311) = (204107127206, 7097676829) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 256 (0,0) = (204107127206, 7097676829) :=
  @joinHigh rowCost 2944 128 128 (0,0) (192287449867, 2649373311) (204107127206, 7097676829) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (204107127206, 7097676829) = (224194345635, 11941772389) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 384 (0,0) = (224194345635, 11941772389) :=
  @joinHigh rowCost 2816 128 256 (0,0) (204107127206, 7097676829) (224194345635, 11941772389) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (224194345635, 11941772389) = (261882363912, 17481820470) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 512 (0,0) = (261882363912, 17481820470) :=
  @joinHigh rowCost 2688 128 384 (0,0) (224194345635, 11941772389) (261882363912, 17481820470) throughHigh2816 high2688

end OppermannP2.HalfGreaves.Reduced.Initial47
