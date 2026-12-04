import OppermannP2.HalfGreavesMixed128Column280

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check280 : check 280 = true := by decide +kernel

private theorem check281 : check 281 = true := by decide +kernel

private theorem check282 : check 282 = true := by decide +kernel

private theorem check283 : check 283 = true := by decide +kernel

private theorem check284 : check 284 = true := by decide +kernel

private theorem check285 : check 285 = true := by decide +kernel

private theorem check286 : check 286 = true := by decide +kernel

private theorem check287 : check 287 = true := by decide +kernel

private theorem column288 : CheckedColumns 280 8 := by
  intro i
  fin_cases i
  · exact check280
  · exact check281
  · exact check282
  · exact check283
  · exact check284
  · exact check285
  · exact check286
  · exact check287

theorem through288 : CheckedColumns 0 288 := @joinColumns 0 280 8 through280 column288

end OppermannP2.HalfGreaves.MixedFamily.Family128
