import OppermannP2.HalfGreavesFamily9216Column176

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check176 : checkBound bounds 10 17 20 176 = true := by
  decide +kernel

private theorem check177 : checkBound bounds 10 17 20 177 = true := by
  decide +kernel

private theorem check178 : checkBound bounds 10 17 20 178 = true := by
  decide +kernel

private theorem check179 : checkBound bounds 10 17 20 179 = true := by
  decide +kernel

private theorem column180 : CheckedColumns 176 4 := by
  intro i
  fin_cases i
  · exact check176
  · exact check177
  · exact check178
  · exact check179

theorem through180 : CheckedColumns 0 180 :=
  @joinColumns 0 176 4 through176 column180

end OppermannP2.HalfGreaves.FullExact.Family9216
