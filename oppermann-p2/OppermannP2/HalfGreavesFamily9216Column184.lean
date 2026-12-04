import OppermannP2.HalfGreavesFamily9216Column180

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check180 : checkBound bounds 10 17 20 180 = true := by
  decide +kernel

private theorem check181 : checkBound bounds 10 17 20 181 = true := by
  decide +kernel

private theorem check182 : checkBound bounds 10 17 20 182 = true := by
  decide +kernel

private theorem check183 : checkBound bounds 10 17 20 183 = true := by
  decide +kernel

private theorem column184 : CheckedColumns 180 4 := by
  intro i
  fin_cases i
  · exact check180
  · exact check181
  · exact check182
  · exact check183

theorem through184 : CheckedColumns 0 184 :=
  @joinColumns 0 180 4 through180 column184

end OppermannP2.HalfGreaves.FullExact.Family9216
