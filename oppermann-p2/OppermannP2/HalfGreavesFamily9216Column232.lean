import OppermannP2.HalfGreavesFamily9216Column228

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check228 : checkBound bounds 10 17 20 228 = true := by
  decide +kernel

private theorem check229 : checkBound bounds 10 17 20 229 = true := by
  decide +kernel

private theorem check230 : checkBound bounds 10 17 20 230 = true := by
  decide +kernel

private theorem check231 : checkBound bounds 10 17 20 231 = true := by
  decide +kernel

private theorem column232 : CheckedColumns 228 4 := by
  intro i
  fin_cases i
  · exact check228
  · exact check229
  · exact check230
  · exact check231

theorem through232 : CheckedColumns 0 232 :=
  @joinColumns 0 228 4 through228 column232

end OppermannP2.HalfGreaves.FullExact.Family9216
