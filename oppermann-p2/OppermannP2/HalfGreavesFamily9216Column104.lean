import OppermannP2.HalfGreavesFamily9216Column100

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check100 : checkBound bounds 10 17 20 100 = true := by
  decide +kernel

private theorem check101 : checkBound bounds 10 17 20 101 = true := by
  decide +kernel

private theorem check102 : checkBound bounds 10 17 20 102 = true := by
  decide +kernel

private theorem check103 : checkBound bounds 10 17 20 103 = true := by
  decide +kernel

private theorem column104 : CheckedColumns 100 4 := by
  intro i
  fin_cases i
  · exact check100
  · exact check101
  · exact check102
  · exact check103

theorem through104 : CheckedColumns 0 104 :=
  @joinColumns 0 100 4 through100 column104

end OppermannP2.HalfGreaves.FullExact.Family9216
