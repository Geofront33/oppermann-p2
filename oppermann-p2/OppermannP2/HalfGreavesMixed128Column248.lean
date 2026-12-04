import OppermannP2.HalfGreavesMixed128Column240

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check240 : check 240 = true := by decide +kernel

private theorem check241 : check 241 = true := by decide +kernel

private theorem check242 : check 242 = true := by decide +kernel

private theorem check243 : check 243 = true := by decide +kernel

private theorem check244 : check 244 = true := by decide +kernel

private theorem check245 : check 245 = true := by decide +kernel

private theorem check246 : check 246 = true := by decide +kernel

private theorem check247 : check 247 = true := by decide +kernel

private theorem column248 : CheckedColumns 240 8 := by
  intro i
  fin_cases i
  · exact check240
  · exact check241
  · exact check242
  · exact check243
  · exact check244
  · exact check245
  · exact check246
  · exact check247

theorem through248 : CheckedColumns 0 248 := @joinColumns 0 240 8 through240 column248

end OppermannP2.HalfGreaves.MixedFamily.Family128
