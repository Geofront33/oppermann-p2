import OppermannP2.HalfGreavesMixed64Column350

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check350 : check 350 = true := by decide +kernel

private theorem check351 : check 351 = true := by decide +kernel

private theorem column352 : CheckedColumns 350 2 := by
  intro i
  fin_cases i
  · exact check350
  · exact check351

theorem through352 : CheckedColumns 0 352 := @joinColumns 0 350 2 through350 column352

end OppermannP2.HalfGreaves.MixedFamily.Family64
