import OppermannP2.HalfGreavesFamily9216Column148

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check148 : checkBound bounds 10 17 20 148 = true := by
  decide +kernel

private theorem check149 : checkBound bounds 10 17 20 149 = true := by
  decide +kernel

private theorem check150 : checkBound bounds 10 17 20 150 = true := by
  decide +kernel

private theorem check151 : checkBound bounds 10 17 20 151 = true := by
  decide +kernel

private theorem column152 : CheckedColumns 148 4 := by
  intro i
  fin_cases i
  · exact check148
  · exact check149
  · exact check150
  · exact check151

theorem through152 : CheckedColumns 0 152 :=
  @joinColumns 0 148 4 through148 column152

end OppermannP2.HalfGreaves.FullExact.Family9216
