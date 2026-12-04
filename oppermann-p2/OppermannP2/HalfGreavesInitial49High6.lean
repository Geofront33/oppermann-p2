import OppermannP2.HalfGreavesInitial49High5

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (419014055233, 230717358852) = (423280825456, 247907743926) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 3200 (0,0) = (423280825456, 247907743926) :=
  @joinHigh rowCost 256 128 3072 (0,0) (419014055233, 230717358852) (423280825456, 247907743926) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (423280825456, 247907743926) = (428942329496, 266052195648) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 3328 (0,0) = (428942329496, 266052195648) :=
  @joinHigh rowCost 128 128 3200 (0,0) (423280825456, 247907743926) (428942329496, 266052195648) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (428942329496, 266052195648) = (432442703472, 285192986182) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 3456 (0,0) = (432442703472, 285192986182) :=
  @joinHigh rowCost 0 128 3328 (0,0) (428942329496, 266052195648) (432442703472, 285192986182) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Initial49
