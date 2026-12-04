import OppermannP2.HalfGreavesMixed128Column312

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check312 : check 312 = true := by decide +kernel

private theorem check313 : check 313 = true := by decide +kernel

private theorem check314 : check 314 = true := by decide +kernel

private theorem check315 : check 315 = true := by decide +kernel

private theorem check316 : check 316 = true := by decide +kernel

private theorem check317 : check 317 = true := by decide +kernel

private theorem check318 : check 318 = true := by decide +kernel

private theorem check319 : check 319 = true := by decide +kernel

private theorem column320 : CheckedColumns 312 8 := by
  intro i
  fin_cases i
  · exact check312
  · exact check313
  · exact check314
  · exact check315
  · exact check316
  · exact check317
  · exact check318
  · exact check319

theorem through320 : CheckedColumns 0 320 := @joinColumns 0 312 8 through312 column320

end OppermannP2.HalfGreaves.MixedFamily.Family128
