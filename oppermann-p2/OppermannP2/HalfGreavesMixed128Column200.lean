import OppermannP2.HalfGreavesMixed128Column192

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check192 : check 192 = true := by decide +kernel

private theorem check193 : check 193 = true := by decide +kernel

private theorem check194 : check 194 = true := by decide +kernel

private theorem check195 : check 195 = true := by decide +kernel

private theorem check196 : check 196 = true := by decide +kernel

private theorem check197 : check 197 = true := by decide +kernel

private theorem check198 : check 198 = true := by decide +kernel

private theorem check199 : check 199 = true := by decide +kernel

private theorem column200 : CheckedColumns 192 8 := by
  intro i
  fin_cases i
  · exact check192
  · exact check193
  · exact check194
  · exact check195
  · exact check196
  · exact check197
  · exact check198
  · exact check199

theorem through200 : CheckedColumns 0 200 := @joinColumns 0 192 8 through192 column200

end OppermannP2.HalfGreaves.MixedFamily.Family128
