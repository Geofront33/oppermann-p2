import OppermannP2.HalfGreavesMixed64Column352

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check352 : check 352 = true := by decide +kernel

private theorem check353 : check 353 = true := by decide +kernel

private theorem column354 : CheckedColumns 352 2 := by
  intro i
  fin_cases i
  · exact check352
  · exact check353

theorem through354 : CheckedColumns 0 354 := @joinColumns 0 352 2 through352 column354

end OppermannP2.HalfGreaves.MixedFamily.Family64
