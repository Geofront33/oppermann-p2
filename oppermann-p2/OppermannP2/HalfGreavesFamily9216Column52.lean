import OppermannP2.HalfGreavesFamily9216Column48

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check48 : checkBound bounds 10 17 20 48 = true := by
  decide +kernel

private theorem check49 : checkBound bounds 10 17 20 49 = true := by
  decide +kernel

private theorem check50 : checkBound bounds 10 17 20 50 = true := by
  decide +kernel

private theorem check51 : checkBound bounds 10 17 20 51 = true := by
  decide +kernel

private theorem column52 : CheckedColumns 48 4 := by
  intro i
  fin_cases i
  · exact check48
  · exact check49
  · exact check50
  · exact check51

theorem through52 : CheckedColumns 0 52 :=
  @joinColumns 0 48 4 through48 column52

end OppermannP2.HalfGreaves.FullExact.Family9216
