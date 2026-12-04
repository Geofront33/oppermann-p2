import OppermannP2.HalfGreavesFamily9216Column80

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check80 : checkBound bounds 10 17 20 80 = true := by
  decide +kernel

private theorem check81 : checkBound bounds 10 17 20 81 = true := by
  decide +kernel

private theorem check82 : checkBound bounds 10 17 20 82 = true := by
  decide +kernel

private theorem check83 : checkBound bounds 10 17 20 83 = true := by
  decide +kernel

private theorem column84 : CheckedColumns 80 4 := by
  intro i
  fin_cases i
  · exact check80
  · exact check81
  · exact check82
  · exact check83

theorem through84 : CheckedColumns 0 84 :=
  @joinColumns 0 80 4 through80 column84

end OppermannP2.HalfGreaves.FullExact.Family9216
