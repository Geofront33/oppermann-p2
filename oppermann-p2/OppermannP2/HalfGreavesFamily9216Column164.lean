import OppermannP2.HalfGreavesFamily9216Column160

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check160 : checkBound bounds 10 17 20 160 = true := by
  decide +kernel

private theorem check161 : checkBound bounds 10 17 20 161 = true := by
  decide +kernel

private theorem check162 : checkBound bounds 10 17 20 162 = true := by
  decide +kernel

private theorem check163 : checkBound bounds 10 17 20 163 = true := by
  decide +kernel

private theorem column164 : CheckedColumns 160 4 := by
  intro i
  fin_cases i
  · exact check160
  · exact check161
  · exact check162
  · exact check163

theorem through164 : CheckedColumns 0 164 :=
  @joinColumns 0 160 4 through160 column164

end OppermannP2.HalfGreaves.FullExact.Family9216
