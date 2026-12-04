import OppermannP2.HalfGreavesFamily9216Column40

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check40 : checkBound bounds 10 17 20 40 = true := by
  decide +kernel

private theorem check41 : checkBound bounds 10 17 20 41 = true := by
  decide +kernel

private theorem check42 : checkBound bounds 10 17 20 42 = true := by
  decide +kernel

private theorem check43 : checkBound bounds 10 17 20 43 = true := by
  decide +kernel

private theorem column44 : CheckedColumns 40 4 := by
  intro i
  fin_cases i
  · exact check40
  · exact check41
  · exact check42
  · exact check43

theorem through44 : CheckedColumns 0 44 :=
  @joinColumns 0 40 4 through40 column44

end OppermannP2.HalfGreaves.FullExact.Family9216
