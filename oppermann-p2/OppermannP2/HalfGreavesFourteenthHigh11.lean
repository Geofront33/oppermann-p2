import OppermannP2.HalfGreavesFourteenthHigh10

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (339655157588, 301238140318) = (341801682336, 315731834727) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 5760 (0,0) = (341801682336, 315731834727) :=
  @joinHigh rowCost 128 128 5632 (0,0) (339655157588, 301238140318) (341801682336, 315731834727) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (341801682336, 315731834727) = (344863445415, 330994532491) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 5888 (0,0) = (344863445415, 330994532491) :=
  @joinHigh rowCost 0 128 5760 (0,0) (341801682336, 315731834727) (344863445415, 330994532491) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Fourteenth
