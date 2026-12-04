import OppermannP2.HalfGreavesMixed128Column216

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check216 : check 216 = true := by decide +kernel

private theorem check217 : check 217 = true := by decide +kernel

private theorem check218 : check 218 = true := by decide +kernel

private theorem check219 : check 219 = true := by decide +kernel

private theorem check220 : check 220 = true := by decide +kernel

private theorem check221 : check 221 = true := by decide +kernel

private theorem check222 : check 222 = true := by decide +kernel

private theorem check223 : check 223 = true := by decide +kernel

private theorem column224 : CheckedColumns 216 8 := by
  intro i
  fin_cases i
  · exact check216
  · exact check217
  · exact check218
  · exact check219
  · exact check220
  · exact check221
  · exact check222
  · exact check223

theorem through224 : CheckedColumns 0 224 := @joinColumns 0 216 8 through216 column224

end OppermannP2.HalfGreaves.MixedFamily.Family128
