import OppermannP2.HalfGreavesFamily9216Column44

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check44 : checkBound bounds 10 17 20 44 = true := by
  decide +kernel

private theorem check45 : checkBound bounds 10 17 20 45 = true := by
  decide +kernel

private theorem check46 : checkBound bounds 10 17 20 46 = true := by
  decide +kernel

private theorem check47 : checkBound bounds 10 17 20 47 = true := by
  decide +kernel

private theorem column48 : CheckedColumns 44 4 := by
  intro i
  fin_cases i
  · exact check44
  · exact check45
  · exact check46
  · exact check47

theorem through48 : CheckedColumns 0 48 :=
  @joinColumns 0 44 4 through44 column48

end OppermannP2.HalfGreaves.FullExact.Family9216
