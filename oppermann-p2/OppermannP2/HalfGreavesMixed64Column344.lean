import OppermannP2.HalfGreavesMixed64Column342

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check342 : check 342 = true := by decide +kernel

private theorem check343 : check 343 = true := by decide +kernel

private theorem column344 : CheckedColumns 342 2 := by
  intro i
  fin_cases i
  · exact check342
  · exact check343

theorem through344 : CheckedColumns 0 344 := @joinColumns 0 342 2 through342 column344

end OppermannP2.HalfGreaves.MixedFamily.Family64
