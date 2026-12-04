import OppermannP2.HalfGreavesMixed128Column232

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check232 : check 232 = true := by decide +kernel

private theorem check233 : check 233 = true := by decide +kernel

private theorem check234 : check 234 = true := by decide +kernel

private theorem check235 : check 235 = true := by decide +kernel

private theorem check236 : check 236 = true := by decide +kernel

private theorem check237 : check 237 = true := by decide +kernel

private theorem check238 : check 238 = true := by decide +kernel

private theorem check239 : check 239 = true := by decide +kernel

private theorem column240 : CheckedColumns 232 8 := by
  intro i
  fin_cases i
  · exact check232
  · exact check233
  · exact check234
  · exact check235
  · exact check236
  · exact check237
  · exact check238
  · exact check239

theorem through240 : CheckedColumns 0 240 := @joinColumns 0 232 8 through232 column240

end OppermannP2.HalfGreaves.MixedFamily.Family128
