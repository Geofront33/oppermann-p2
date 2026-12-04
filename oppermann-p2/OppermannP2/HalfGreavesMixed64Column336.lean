import OppermannP2.HalfGreavesMixed64Column328

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check328 : check 328 = true := by decide +kernel

private theorem check329 : check 329 = true := by decide +kernel

private theorem check330 : check 330 = true := by decide +kernel

private theorem check331 : check 331 = true := by decide +kernel

private theorem check332 : check 332 = true := by decide +kernel

private theorem check333 : check 333 = true := by decide +kernel

private theorem check334 : check 334 = true := by decide +kernel

private theorem check335 : check 335 = true := by decide +kernel

private theorem column336 : CheckedColumns 328 8 := by
  intro i
  fin_cases i
  · exact check328
  · exact check329
  · exact check330
  · exact check331
  · exact check332
  · exact check333
  · exact check334
  · exact check335

theorem through336 : CheckedColumns 0 336 := @joinColumns 0 328 8 through328 column336

end OppermannP2.HalfGreaves.MixedFamily.Family64
