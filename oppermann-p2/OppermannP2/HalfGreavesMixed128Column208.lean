import OppermannP2.HalfGreavesMixed128Column200

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check200 : check 200 = true := by decide +kernel

private theorem check201 : check 201 = true := by decide +kernel

private theorem check202 : check 202 = true := by decide +kernel

private theorem check203 : check 203 = true := by decide +kernel

private theorem check204 : check 204 = true := by decide +kernel

private theorem check205 : check 205 = true := by decide +kernel

private theorem check206 : check 206 = true := by decide +kernel

private theorem check207 : check 207 = true := by decide +kernel

private theorem column208 : CheckedColumns 200 8 := by
  intro i
  fin_cases i
  · exact check200
  · exact check201
  · exact check202
  · exact check203
  · exact check204
  · exact check205
  · exact check206
  · exact check207

theorem through208 : CheckedColumns 0 208 := @joinColumns 0 200 8 through200 column208

end OppermannP2.HalfGreaves.MixedFamily.Family128
