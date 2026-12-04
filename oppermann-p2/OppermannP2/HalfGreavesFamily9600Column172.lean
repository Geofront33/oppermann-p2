import OppermannP2.HalfGreavesFamily9600Column168

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check168 : check 168 = true := by decide +kernel

private theorem check169 : check 169 = true := by decide +kernel

private theorem check170 : check 170 = true := by decide +kernel

private theorem check171 : check 171 = true := by decide +kernel

private theorem column172 : CheckedColumns 168 4 := by
  intro i
  fin_cases i
  · exact check168
  · exact check169
  · exact check170
  · exact check171

theorem through172 : CheckedColumns 0 172 := @joinColumns 0 168 4 through168 column172

end OppermannP2.HalfGreaves.CachedProfile.Family9600
