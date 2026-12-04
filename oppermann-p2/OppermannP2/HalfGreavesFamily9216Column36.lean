import OppermannP2.HalfGreavesFamily9216Column32

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check32 : checkBound bounds 10 17 20 32 = true := by
  decide +kernel

private theorem check33 : checkBound bounds 10 17 20 33 = true := by
  decide +kernel

private theorem check34 : checkBound bounds 10 17 20 34 = true := by
  decide +kernel

private theorem check35 : checkBound bounds 10 17 20 35 = true := by
  decide +kernel

private theorem column36 : CheckedColumns 32 4 := by
  intro i
  fin_cases i
  · exact check32
  · exact check33
  · exact check34
  · exact check35

theorem through36 : CheckedColumns 0 36 :=
  @joinColumns 0 32 4 through32 column36

end OppermannP2.HalfGreaves.FullExact.Family9216
