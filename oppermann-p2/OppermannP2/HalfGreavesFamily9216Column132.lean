import OppermannP2.HalfGreavesFamily9216Column128

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check128 : checkBound bounds 10 17 20 128 = true := by
  decide +kernel

private theorem check129 : checkBound bounds 10 17 20 129 = true := by
  decide +kernel

private theorem check130 : checkBound bounds 10 17 20 130 = true := by
  decide +kernel

private theorem check131 : checkBound bounds 10 17 20 131 = true := by
  decide +kernel

private theorem column132 : CheckedColumns 128 4 := by
  intro i
  fin_cases i
  · exact check128
  · exact check129
  · exact check130
  · exact check131

theorem through132 : CheckedColumns 0 132 :=
  @joinColumns 0 128 4 through128 column132

end OppermannP2.HalfGreaves.FullExact.Family9216
