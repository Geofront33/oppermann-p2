import OppermannP2.HalfGreavesInitial42High1

namespace OppermannP2.HalfGreaves.Reduced.Initial42

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (368394151388, 59378363935) = (378014589874, 70497465237) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 1152 (0,0) = (378014589874, 70497465237) :=
  @joinHigh rowCost 1408 128 1024 (0,0) (368394151388, 59378363935) (378014589874, 70497465237) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (378014589874, 70497465237) = (387387498227, 82261778013) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 1280 (0,0) = (387387498227, 82261778013) :=
  @joinHigh rowCost 1280 128 1152 (0,0) (378014589874, 70497465237) (387387498227, 82261778013) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (387387498227, 82261778013) = (399940287180, 94750140461) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 1408 (0,0) = (399940287180, 94750140461) :=
  @joinHigh rowCost 1152 128 1280 (0,0) (387387498227, 82261778013) (399940287180, 94750140461) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (399940287180, 94750140461) = (410989344457, 108039116345) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 1536 (0,0) = (410989344457, 108039116345) :=
  @joinHigh rowCost 1024 128 1408 (0,0) (399940287180, 94750140461) (410989344457, 108039116345) throughHigh1152 high1024

end OppermannP2.HalfGreaves.Reduced.Initial42
