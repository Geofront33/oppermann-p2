import OppermannP2.HalfGreavesFamily9216Column76

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check76 : checkBound bounds 10 17 20 76 = true := by
  decide +kernel

private theorem check77 : checkBound bounds 10 17 20 77 = true := by
  decide +kernel

private theorem check78 : checkBound bounds 10 17 20 78 = true := by
  decide +kernel

private theorem check79 : checkBound bounds 10 17 20 79 = true := by
  decide +kernel

private theorem column80 : CheckedColumns 76 4 := by
  intro i
  fin_cases i
  · exact check76
  · exact check77
  · exact check78
  · exact check79

theorem through80 : CheckedColumns 0 80 :=
  @joinColumns 0 76 4 through76 column80

end OppermannP2.HalfGreaves.FullExact.Family9216
