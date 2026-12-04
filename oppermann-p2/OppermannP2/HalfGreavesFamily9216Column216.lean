import OppermannP2.HalfGreavesFamily9216Column212

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check212 : checkBound bounds 10 17 20 212 = true := by
  decide +kernel

private theorem check213 : checkBound bounds 10 17 20 213 = true := by
  decide +kernel

private theorem check214 : checkBound bounds 10 17 20 214 = true := by
  decide +kernel

private theorem check215 : checkBound bounds 10 17 20 215 = true := by
  decide +kernel

private theorem column216 : CheckedColumns 212 4 := by
  intro i
  fin_cases i
  · exact check212
  · exact check213
  · exact check214
  · exact check215

theorem through216 : CheckedColumns 0 216 :=
  @joinColumns 0 212 4 through212 column216

end OppermannP2.HalfGreaves.FullExact.Family9216
