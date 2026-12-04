import OppermannP2.HalfGreavesFamily9216Column204

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check204 : checkBound bounds 10 17 20 204 = true := by
  decide +kernel

private theorem check205 : checkBound bounds 10 17 20 205 = true := by
  decide +kernel

private theorem check206 : checkBound bounds 10 17 20 206 = true := by
  decide +kernel

private theorem check207 : checkBound bounds 10 17 20 207 = true := by
  decide +kernel

private theorem column208 : CheckedColumns 204 4 := by
  intro i
  fin_cases i
  · exact check204
  · exact check205
  · exact check206
  · exact check207

theorem through208 : CheckedColumns 0 208 :=
  @joinColumns 0 204 4 through204 column208

end OppermannP2.HalfGreaves.FullExact.Family9216
