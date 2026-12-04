import OppermannP2.HalfGreavesMixed128Column176

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check176 : check 176 = true := by decide +kernel

private theorem check177 : check 177 = true := by decide +kernel

private theorem check178 : check 178 = true := by decide +kernel

private theorem check179 : check 179 = true := by decide +kernel

private theorem check180 : check 180 = true := by decide +kernel

private theorem check181 : check 181 = true := by decide +kernel

private theorem check182 : check 182 = true := by decide +kernel

private theorem check183 : check 183 = true := by decide +kernel

private theorem column184 : CheckedColumns 176 8 := by
  intro i
  fin_cases i
  · exact check176
  · exact check177
  · exact check178
  · exact check179
  · exact check180
  · exact check181
  · exact check182
  · exact check183

theorem through184 : CheckedColumns 0 184 := @joinColumns 0 176 8 through176 column184

end OppermannP2.HalfGreaves.MixedFamily.Family128
