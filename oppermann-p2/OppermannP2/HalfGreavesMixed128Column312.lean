import OppermannP2.HalfGreavesMixed128Column304

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check304 : check 304 = true := by decide +kernel

private theorem check305 : check 305 = true := by decide +kernel

private theorem check306 : check 306 = true := by decide +kernel

private theorem check307 : check 307 = true := by decide +kernel

private theorem check308 : check 308 = true := by decide +kernel

private theorem check309 : check 309 = true := by decide +kernel

private theorem check310 : check 310 = true := by decide +kernel

private theorem check311 : check 311 = true := by decide +kernel

private theorem column312 : CheckedColumns 304 8 := by
  intro i
  fin_cases i
  · exact check304
  · exact check305
  · exact check306
  · exact check307
  · exact check308
  · exact check309
  · exact check310
  · exact check311

theorem through312 : CheckedColumns 0 312 := @joinColumns 0 304 8 through304 column312

end OppermannP2.HalfGreaves.MixedFamily.Family128
