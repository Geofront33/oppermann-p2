import OppermannP2.HalfGreavesFamily9216Column164

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check164 : checkBound bounds 10 17 20 164 = true := by
  decide +kernel

private theorem check165 : checkBound bounds 10 17 20 165 = true := by
  decide +kernel

private theorem check166 : checkBound bounds 10 17 20 166 = true := by
  decide +kernel

private theorem check167 : checkBound bounds 10 17 20 167 = true := by
  decide +kernel

private theorem column168 : CheckedColumns 164 4 := by
  intro i
  fin_cases i
  · exact check164
  · exact check165
  · exact check166
  · exact check167

theorem through168 : CheckedColumns 0 168 :=
  @joinColumns 0 164 4 through164 column168

end OppermannP2.HalfGreaves.FullExact.Family9216
