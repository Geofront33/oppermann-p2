import OppermannP2.HalfGreavesMixed128Column208

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check208 : check 208 = true := by decide +kernel

private theorem check209 : check 209 = true := by decide +kernel

private theorem check210 : check 210 = true := by decide +kernel

private theorem check211 : check 211 = true := by decide +kernel

private theorem check212 : check 212 = true := by decide +kernel

private theorem check213 : check 213 = true := by decide +kernel

private theorem check214 : check 214 = true := by decide +kernel

private theorem check215 : check 215 = true := by decide +kernel

private theorem column216 : CheckedColumns 208 8 := by
  intro i
  fin_cases i
  · exact check208
  · exact check209
  · exact check210
  · exact check211
  · exact check212
  · exact check213
  · exact check214
  · exact check215

theorem through216 : CheckedColumns 0 216 := @joinColumns 0 208 8 through208 column216

end OppermannP2.HalfGreaves.MixedFamily.Family128
