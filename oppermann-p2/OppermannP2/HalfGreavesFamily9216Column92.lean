import OppermannP2.HalfGreavesFamily9216Column88

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check88 : checkBound bounds 10 17 20 88 = true := by
  decide +kernel

private theorem check89 : checkBound bounds 10 17 20 89 = true := by
  decide +kernel

private theorem check90 : checkBound bounds 10 17 20 90 = true := by
  decide +kernel

private theorem check91 : checkBound bounds 10 17 20 91 = true := by
  decide +kernel

private theorem column92 : CheckedColumns 88 4 := by
  intro i
  fin_cases i
  · exact check88
  · exact check89
  · exact check90
  · exact check91

theorem through92 : CheckedColumns 0 92 :=
  @joinColumns 0 88 4 through88 column92

end OppermannP2.HalfGreaves.FullExact.Family9216
