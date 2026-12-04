import OppermannP2.HalfGreavesFamily9216Column136

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check136 : checkBound bounds 10 17 20 136 = true := by
  decide +kernel

private theorem check137 : checkBound bounds 10 17 20 137 = true := by
  decide +kernel

private theorem check138 : checkBound bounds 10 17 20 138 = true := by
  decide +kernel

private theorem check139 : checkBound bounds 10 17 20 139 = true := by
  decide +kernel

private theorem column140 : CheckedColumns 136 4 := by
  intro i
  fin_cases i
  · exact check136
  · exact check137
  · exact check138
  · exact check139

theorem through140 : CheckedColumns 0 140 :=
  @joinColumns 0 136 4 through136 column140

end OppermannP2.HalfGreaves.FullExact.Family9216
