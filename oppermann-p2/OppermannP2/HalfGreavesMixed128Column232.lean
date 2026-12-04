import OppermannP2.HalfGreavesMixed128Column224

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check224 : check 224 = true := by decide +kernel

private theorem check225 : check 225 = true := by decide +kernel

private theorem check226 : check 226 = true := by decide +kernel

private theorem check227 : check 227 = true := by decide +kernel

private theorem check228 : check 228 = true := by decide +kernel

private theorem check229 : check 229 = true := by decide +kernel

private theorem check230 : check 230 = true := by decide +kernel

private theorem check231 : check 231 = true := by decide +kernel

private theorem column232 : CheckedColumns 224 8 := by
  intro i
  fin_cases i
  · exact check224
  · exact check225
  · exact check226
  · exact check227
  · exact check228
  · exact check229
  · exact check230
  · exact check231

theorem through232 : CheckedColumns 0 232 := @joinColumns 0 224 8 through224 column232

end OppermannP2.HalfGreaves.MixedFamily.Family128
