import OppermannP2.HalfGreavesMixed128Column320

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check320 : check 320 = true := by decide +kernel

private theorem check321 : check 321 = true := by decide +kernel

private theorem check322 : check 322 = true := by decide +kernel

private theorem check323 : check 323 = true := by decide +kernel

private theorem column324 : CheckedColumns 320 4 := by
  intro i
  fin_cases i
  · exact check320
  · exact check321
  · exact check322
  · exact check323

theorem through324 : CheckedColumns 0 324 := @joinColumns 0 320 4 through320 column324

end OppermannP2.HalfGreaves.MixedFamily.Family128
