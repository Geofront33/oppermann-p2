import OppermannP2.HalfGreavesInitial54High0

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (227934650071, 13154981654) = (244538203854, 18032559770) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 640 (0,0) = (244538203854, 18032559770) :=
  @joinHigh rowCost 3456 128 512 (0,0) (227934650071, 13154981654) (244538203854, 18032559770) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (244538203854, 18032559770) = (264027739355, 23270822168) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 768 (0,0) = (264027739355, 23270822168) :=
  @joinHigh rowCost 3328 128 640 (0,0) (244538203854, 18032559770) (264027739355, 23270822168) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (264027739355, 23270822168) = (273491684499, 28888693784) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 896 (0,0) = (273491684499, 28888693784) :=
  @joinHigh rowCost 3200 128 768 (0,0) (264027739355, 23270822168) (273491684499, 28888693784) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (273491684499, 28888693784) = (286528784413, 34922094784) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 1024 (0,0) = (286528784413, 34922094784) :=
  @joinHigh rowCost 3072 128 896 (0,0) (273491684499, 28888693784) (286528784413, 34922094784) throughHigh3200 high3072

end OppermannP2.HalfGreaves.Reduced.Initial54
