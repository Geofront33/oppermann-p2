import OppermannP2.HalfGreavesMixed64Column354

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check354 : check 354 = true := by decide +kernel

private theorem check355 : check 355 = true := by decide +kernel

private theorem column356 : CheckedColumns 354 2 := by
  intro i
  fin_cases i
  · exact check354
  · exact check355

theorem through356 : CheckedColumns 0 356 := @joinColumns 0 354 2 through354 column356

end OppermannP2.HalfGreaves.MixedFamily.Family64
