import OppermannP2.HalfGreavesFamily9216Column8

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check8 : checkBound bounds 10 17 20 8 = true := by
  decide +kernel

private theorem check9 : checkBound bounds 10 17 20 9 = true := by
  decide +kernel

private theorem check10 : checkBound bounds 10 17 20 10 = true := by
  decide +kernel

private theorem check11 : checkBound bounds 10 17 20 11 = true := by
  decide +kernel

private theorem column12 : CheckedColumns 8 4 := by
  intro i
  fin_cases i
  · exact check8
  · exact check9
  · exact check10
  · exact check11

theorem through12 : CheckedColumns 0 12 :=
  @joinColumns 0 8 4 through8 column12

end OppermannP2.HalfGreaves.FullExact.Family9216
