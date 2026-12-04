import OppermannP2.HalfGreavesMixed64Column320

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check320 : check 320 = true := by decide +kernel

private theorem check321 : check 321 = true := by decide +kernel

private theorem check322 : check 322 = true := by decide +kernel

private theorem check323 : check 323 = true := by decide +kernel

private theorem check324 : check 324 = true := by decide +kernel

private theorem check325 : check 325 = true := by decide +kernel

private theorem check326 : check 326 = true := by decide +kernel

private theorem check327 : check 327 = true := by decide +kernel

private theorem column328 : CheckedColumns 320 8 := by
  intro i
  fin_cases i
  · exact check320
  · exact check321
  · exact check322
  · exact check323
  · exact check324
  · exact check325
  · exact check326
  · exact check327

theorem through328 : CheckedColumns 0 328 := @joinColumns 0 320 8 through320 column328

end OppermannP2.HalfGreaves.MixedFamily.Family64
