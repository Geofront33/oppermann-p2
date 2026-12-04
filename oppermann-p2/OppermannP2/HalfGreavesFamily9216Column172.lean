import OppermannP2.HalfGreavesFamily9216Column168

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check168 : checkBound bounds 10 17 20 168 = true := by
  decide +kernel

private theorem check169 : checkBound bounds 10 17 20 169 = true := by
  decide +kernel

private theorem check170 : checkBound bounds 10 17 20 170 = true := by
  decide +kernel

private theorem check171 : checkBound bounds 10 17 20 171 = true := by
  decide +kernel

private theorem column172 : CheckedColumns 168 4 := by
  intro i
  fin_cases i
  · exact check168
  · exact check169
  · exact check170
  · exact check171

theorem through172 : CheckedColumns 0 172 :=
  @joinColumns 0 168 4 through168 column172

end OppermannP2.HalfGreaves.FullExact.Family9216
