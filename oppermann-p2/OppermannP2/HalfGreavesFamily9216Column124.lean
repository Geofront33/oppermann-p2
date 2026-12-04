import OppermannP2.HalfGreavesFamily9216Column120

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check120 : checkBound bounds 10 17 20 120 = true := by
  decide +kernel

private theorem check121 : checkBound bounds 10 17 20 121 = true := by
  decide +kernel

private theorem check122 : checkBound bounds 10 17 20 122 = true := by
  decide +kernel

private theorem check123 : checkBound bounds 10 17 20 123 = true := by
  decide +kernel

private theorem column124 : CheckedColumns 120 4 := by
  intro i
  fin_cases i
  · exact check120
  · exact check121
  · exact check122
  · exact check123

theorem through124 : CheckedColumns 0 124 :=
  @joinColumns 0 120 4 through120 column124

end OppermannP2.HalfGreaves.FullExact.Family9216
