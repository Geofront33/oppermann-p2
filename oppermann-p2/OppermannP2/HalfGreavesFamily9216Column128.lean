import OppermannP2.HalfGreavesFamily9216Column124

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check124 : checkBound bounds 10 17 20 124 = true := by
  decide +kernel

private theorem check125 : checkBound bounds 10 17 20 125 = true := by
  decide +kernel

private theorem check126 : checkBound bounds 10 17 20 126 = true := by
  decide +kernel

private theorem check127 : checkBound bounds 10 17 20 127 = true := by
  decide +kernel

private theorem column128 : CheckedColumns 124 4 := by
  intro i
  fin_cases i
  · exact check124
  · exact check125
  · exact check126
  · exact check127

theorem through128 : CheckedColumns 0 128 :=
  @joinColumns 0 124 4 through124 column128

end OppermannP2.HalfGreaves.FullExact.Family9216
