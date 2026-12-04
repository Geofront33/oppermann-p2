import OppermannP2.HalfGreavesFamily9216Column36

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check36 : checkBound bounds 10 17 20 36 = true := by
  decide +kernel

private theorem check37 : checkBound bounds 10 17 20 37 = true := by
  decide +kernel

private theorem check38 : checkBound bounds 10 17 20 38 = true := by
  decide +kernel

private theorem check39 : checkBound bounds 10 17 20 39 = true := by
  decide +kernel

private theorem column40 : CheckedColumns 36 4 := by
  intro i
  fin_cases i
  · exact check36
  · exact check37
  · exact check38
  · exact check39

theorem through40 : CheckedColumns 0 40 :=
  @joinColumns 0 36 4 through36 column40

end OppermannP2.HalfGreaves.FullExact.Family9216
