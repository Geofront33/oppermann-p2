import OppermannP2.HalfGreavesMixed128Column332

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check332 : check 332 = true := by decide +kernel

private theorem check333 : check 333 = true := by decide +kernel

private theorem check334 : check 334 = true := by decide +kernel

private theorem check335 : check 335 = true := by decide +kernel

private theorem column336 : CheckedColumns 332 4 := by
  intro i
  fin_cases i
  · exact check332
  · exact check333
  · exact check334
  · exact check335

theorem through336 : CheckedColumns 0 336 := @joinColumns 0 332 4 through332 column336

end OppermannP2.HalfGreaves.MixedFamily.Family128
