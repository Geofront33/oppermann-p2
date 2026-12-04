import OppermannP2.HalfGreavesMixed128Column328

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check328 : check 328 = true := by decide +kernel

private theorem check329 : check 329 = true := by decide +kernel

private theorem check330 : check 330 = true := by decide +kernel

private theorem check331 : check 331 = true := by decide +kernel

private theorem column332 : CheckedColumns 328 4 := by
  intro i
  fin_cases i
  · exact check328
  · exact check329
  · exact check330
  · exact check331

theorem through332 : CheckedColumns 0 332 := @joinColumns 0 328 4 through328 column332

end OppermannP2.HalfGreaves.MixedFamily.Family128
