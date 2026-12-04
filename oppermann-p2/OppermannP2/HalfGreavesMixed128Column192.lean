import OppermannP2.HalfGreavesMixed128Column184

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check184 : check 184 = true := by decide +kernel

private theorem check185 : check 185 = true := by decide +kernel

private theorem check186 : check 186 = true := by decide +kernel

private theorem check187 : check 187 = true := by decide +kernel

private theorem check188 : check 188 = true := by decide +kernel

private theorem check189 : check 189 = true := by decide +kernel

private theorem check190 : check 190 = true := by decide +kernel

private theorem check191 : check 191 = true := by decide +kernel

private theorem column192 : CheckedColumns 184 8 := by
  intro i
  fin_cases i
  · exact check184
  · exact check185
  · exact check186
  · exact check187
  · exact check188
  · exact check189
  · exact check190
  · exact check191

theorem through192 : CheckedColumns 0 192 := @joinColumns 0 184 8 through184 column192

end OppermannP2.HalfGreaves.MixedFamily.Family128
