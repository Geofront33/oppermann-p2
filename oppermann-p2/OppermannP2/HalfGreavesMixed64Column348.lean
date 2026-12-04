import OppermannP2.HalfGreavesMixed64Column346

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check346 : check 346 = true := by decide +kernel

private theorem check347 : check 347 = true := by decide +kernel

private theorem column348 : CheckedColumns 346 2 := by
  intro i
  fin_cases i
  · exact check346
  · exact check347

theorem through348 : CheckedColumns 0 348 := @joinColumns 0 346 2 through346 column348

end OppermannP2.HalfGreaves.MixedFamily.Family64
