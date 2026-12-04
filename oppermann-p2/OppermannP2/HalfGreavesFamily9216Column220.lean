import OppermannP2.HalfGreavesFamily9216Column216

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check216 : checkBound bounds 10 17 20 216 = true := by
  decide +kernel

private theorem check217 : checkBound bounds 10 17 20 217 = true := by
  decide +kernel

private theorem check218 : checkBound bounds 10 17 20 218 = true := by
  decide +kernel

private theorem check219 : checkBound bounds 10 17 20 219 = true := by
  decide +kernel

private theorem column220 : CheckedColumns 216 4 := by
  intro i
  fin_cases i
  · exact check216
  · exact check217
  · exact check218
  · exact check219

theorem through220 : CheckedColumns 0 220 :=
  @joinColumns 0 216 4 through216 column220

end OppermannP2.HalfGreaves.FullExact.Family9216
