import OppermannP2.HalfGreavesFamily9216Column188

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check188 : checkBound bounds 10 17 20 188 = true := by
  decide +kernel

private theorem check189 : checkBound bounds 10 17 20 189 = true := by
  decide +kernel

private theorem check190 : checkBound bounds 10 17 20 190 = true := by
  decide +kernel

private theorem check191 : checkBound bounds 10 17 20 191 = true := by
  decide +kernel

private theorem column192 : CheckedColumns 188 4 := by
  intro i
  fin_cases i
  · exact check188
  · exact check189
  · exact check190
  · exact check191

theorem through192 : CheckedColumns 0 192 :=
  @joinColumns 0 188 4 through188 column192

end OppermannP2.HalfGreaves.FullExact.Family9216
