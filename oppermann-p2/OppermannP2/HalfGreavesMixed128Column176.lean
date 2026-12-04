import OppermannP2.HalfGreavesMixed128Column168

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check168 : check 168 = true := by decide +kernel

private theorem check169 : check 169 = true := by decide +kernel

private theorem check170 : check 170 = true := by decide +kernel

private theorem check171 : check 171 = true := by decide +kernel

private theorem check172 : check 172 = true := by decide +kernel

private theorem check173 : check 173 = true := by decide +kernel

private theorem check174 : check 174 = true := by decide +kernel

private theorem check175 : check 175 = true := by decide +kernel

private theorem column176 : CheckedColumns 168 8 := by
  intro i
  fin_cases i
  · exact check168
  · exact check169
  · exact check170
  · exact check171
  · exact check172
  · exact check173
  · exact check174
  · exact check175

theorem through176 : CheckedColumns 0 176 := @joinColumns 0 168 8 through168 column176

end OppermannP2.HalfGreaves.MixedFamily.Family128
