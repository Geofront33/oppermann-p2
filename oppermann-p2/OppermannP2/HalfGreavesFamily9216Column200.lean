import OppermannP2.HalfGreavesFamily9216Column196

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check196 : checkBound bounds 10 17 20 196 = true := by
  decide +kernel

private theorem check197 : checkBound bounds 10 17 20 197 = true := by
  decide +kernel

private theorem check198 : checkBound bounds 10 17 20 198 = true := by
  decide +kernel

private theorem check199 : checkBound bounds 10 17 20 199 = true := by
  decide +kernel

private theorem column200 : CheckedColumns 196 4 := by
  intro i
  fin_cases i
  · exact check196
  · exact check197
  · exact check198
  · exact check199

theorem through200 : CheckedColumns 0 200 :=
  @joinColumns 0 196 4 through196 column200

end OppermannP2.HalfGreaves.FullExact.Family9216
