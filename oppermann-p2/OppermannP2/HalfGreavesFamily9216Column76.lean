import OppermannP2.HalfGreavesFamily9216Column72

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check72 : checkBound bounds 10 17 20 72 = true := by
  decide +kernel

private theorem check73 : checkBound bounds 10 17 20 73 = true := by
  decide +kernel

private theorem check74 : checkBound bounds 10 17 20 74 = true := by
  decide +kernel

private theorem check75 : checkBound bounds 10 17 20 75 = true := by
  decide +kernel

private theorem column76 : CheckedColumns 72 4 := by
  intro i
  fin_cases i
  · exact check72
  · exact check73
  · exact check74
  · exact check75

theorem through76 : CheckedColumns 0 76 :=
  @joinColumns 0 72 4 through72 column76

end OppermannP2.HalfGreaves.FullExact.Family9216
