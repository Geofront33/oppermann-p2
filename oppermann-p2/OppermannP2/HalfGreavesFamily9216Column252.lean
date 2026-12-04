import OppermannP2.HalfGreavesFamily9216Column248

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check248 : checkBound bounds 10 17 20 248 = true := by
  decide +kernel

private theorem check249 : checkBound bounds 10 17 20 249 = true := by
  decide +kernel

private theorem check250 : checkBound bounds 10 17 20 250 = true := by
  decide +kernel

private theorem check251 : checkBound bounds 10 17 20 251 = true := by
  decide +kernel

private theorem column252 : CheckedColumns 248 4 := by
  intro i
  fin_cases i
  · exact check248
  · exact check249
  · exact check250
  · exact check251

theorem through252 : CheckedColumns 0 252 :=
  @joinColumns 0 248 4 through248 column252

end OppermannP2.HalfGreaves.FullExact.Family9216
