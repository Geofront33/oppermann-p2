import OppermannP2.HalfGreavesFamily9216Column28

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check28 : checkBound bounds 10 17 20 28 = true := by
  decide +kernel

private theorem check29 : checkBound bounds 10 17 20 29 = true := by
  decide +kernel

private theorem check30 : checkBound bounds 10 17 20 30 = true := by
  decide +kernel

private theorem check31 : checkBound bounds 10 17 20 31 = true := by
  decide +kernel

private theorem column32 : CheckedColumns 28 4 := by
  intro i
  fin_cases i
  · exact check28
  · exact check29
  · exact check30
  · exact check31

theorem through32 : CheckedColumns 0 32 :=
  @joinColumns 0 28 4 through28 column32

end OppermannP2.HalfGreaves.FullExact.Family9216
