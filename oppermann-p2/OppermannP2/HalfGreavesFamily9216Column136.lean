import OppermannP2.HalfGreavesFamily9216Column132

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check132 : checkBound bounds 10 17 20 132 = true := by
  decide +kernel

private theorem check133 : checkBound bounds 10 17 20 133 = true := by
  decide +kernel

private theorem check134 : checkBound bounds 10 17 20 134 = true := by
  decide +kernel

private theorem check135 : checkBound bounds 10 17 20 135 = true := by
  decide +kernel

private theorem column136 : CheckedColumns 132 4 := by
  intro i
  fin_cases i
  · exact check132
  · exact check133
  · exact check134
  · exact check135

theorem through136 : CheckedColumns 0 136 :=
  @joinColumns 0 132 4 through132 column136

end OppermannP2.HalfGreaves.FullExact.Family9216
