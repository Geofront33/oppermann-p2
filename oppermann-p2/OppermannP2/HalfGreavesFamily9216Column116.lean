import OppermannP2.HalfGreavesFamily9216Column112

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check112 : checkBound bounds 10 17 20 112 = true := by
  decide +kernel

private theorem check113 : checkBound bounds 10 17 20 113 = true := by
  decide +kernel

private theorem check114 : checkBound bounds 10 17 20 114 = true := by
  decide +kernel

private theorem check115 : checkBound bounds 10 17 20 115 = true := by
  decide +kernel

private theorem column116 : CheckedColumns 112 4 := by
  intro i
  fin_cases i
  · exact check112
  · exact check113
  · exact check114
  · exact check115

theorem through116 : CheckedColumns 0 116 :=
  @joinColumns 0 112 4 through112 column116

end OppermannP2.HalfGreaves.FullExact.Family9216
