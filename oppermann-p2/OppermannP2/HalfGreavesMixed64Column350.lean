import OppermannP2.HalfGreavesMixed64Column348

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check348 : check 348 = true := by decide +kernel

private theorem check349 : check 349 = true := by decide +kernel

private theorem column350 : CheckedColumns 348 2 := by
  intro i
  fin_cases i
  · exact check348
  · exact check349

theorem through350 : CheckedColumns 0 350 := @joinColumns 0 348 2 through348 column350

end OppermannP2.HalfGreaves.MixedFamily.Family64
