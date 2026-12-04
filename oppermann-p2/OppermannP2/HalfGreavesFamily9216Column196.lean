import OppermannP2.HalfGreavesFamily9216Column192

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check192 : checkBound bounds 10 17 20 192 = true := by
  decide +kernel

private theorem check193 : checkBound bounds 10 17 20 193 = true := by
  decide +kernel

private theorem check194 : checkBound bounds 10 17 20 194 = true := by
  decide +kernel

private theorem check195 : checkBound bounds 10 17 20 195 = true := by
  decide +kernel

private theorem column196 : CheckedColumns 192 4 := by
  intro i
  fin_cases i
  · exact check192
  · exact check193
  · exact check194
  · exact check195

theorem through196 : CheckedColumns 0 196 :=
  @joinColumns 0 192 4 through192 column196

end OppermannP2.HalfGreaves.FullExact.Family9216
