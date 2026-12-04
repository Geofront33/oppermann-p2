import OppermannP2.HalfGreavesMixed128Column264

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check264 : check 264 = true := by decide +kernel

private theorem check265 : check 265 = true := by decide +kernel

private theorem check266 : check 266 = true := by decide +kernel

private theorem check267 : check 267 = true := by decide +kernel

private theorem check268 : check 268 = true := by decide +kernel

private theorem check269 : check 269 = true := by decide +kernel

private theorem check270 : check 270 = true := by decide +kernel

private theorem check271 : check 271 = true := by decide +kernel

private theorem column272 : CheckedColumns 264 8 := by
  intro i
  fin_cases i
  · exact check264
  · exact check265
  · exact check266
  · exact check267
  · exact check268
  · exact check269
  · exact check270
  · exact check271

theorem through272 : CheckedColumns 0 272 := @joinColumns 0 264 8 through264 column272

end OppermannP2.HalfGreaves.MixedFamily.Family128
