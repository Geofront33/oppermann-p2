import OppermannP2.HalfGreavesMixed128Column288

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check288 : check 288 = true := by decide +kernel

private theorem check289 : check 289 = true := by decide +kernel

private theorem check290 : check 290 = true := by decide +kernel

private theorem check291 : check 291 = true := by decide +kernel

private theorem check292 : check 292 = true := by decide +kernel

private theorem check293 : check 293 = true := by decide +kernel

private theorem check294 : check 294 = true := by decide +kernel

private theorem check295 : check 295 = true := by decide +kernel

private theorem column296 : CheckedColumns 288 8 := by
  intro i
  fin_cases i
  · exact check288
  · exact check289
  · exact check290
  · exact check291
  · exact check292
  · exact check293
  · exact check294
  · exact check295

theorem through296 : CheckedColumns 0 296 := @joinColumns 0 288 8 through288 column296

end OppermannP2.HalfGreaves.MixedFamily.Family128
