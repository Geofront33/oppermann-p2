import OppermannP2.HalfGreavesFamily9216Column140

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check140 : checkBound bounds 10 17 20 140 = true := by
  decide +kernel

private theorem check141 : checkBound bounds 10 17 20 141 = true := by
  decide +kernel

private theorem check142 : checkBound bounds 10 17 20 142 = true := by
  decide +kernel

private theorem check143 : checkBound bounds 10 17 20 143 = true := by
  decide +kernel

private theorem column144 : CheckedColumns 140 4 := by
  intro i
  fin_cases i
  · exact check140
  · exact check141
  · exact check142
  · exact check143

theorem through144 : CheckedColumns 0 144 :=
  @joinColumns 0 140 4 through140 column144

end OppermannP2.HalfGreaves.FullExact.Family9216
