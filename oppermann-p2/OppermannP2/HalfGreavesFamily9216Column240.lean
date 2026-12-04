import OppermannP2.HalfGreavesFamily9216Column236

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check236 : checkBound bounds 10 17 20 236 = true := by
  decide +kernel

private theorem check237 : checkBound bounds 10 17 20 237 = true := by
  decide +kernel

private theorem check238 : checkBound bounds 10 17 20 238 = true := by
  decide +kernel

private theorem check239 : checkBound bounds 10 17 20 239 = true := by
  decide +kernel

private theorem column240 : CheckedColumns 236 4 := by
  intro i
  fin_cases i
  · exact check236
  · exact check237
  · exact check238
  · exact check239

theorem through240 : CheckedColumns 0 240 :=
  @joinColumns 0 236 4 through236 column240

end OppermannP2.HalfGreaves.FullExact.Family9216
