import OppermannP2.HalfGreavesFamily9600Column208

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check208 : check 208 = true := by decide +kernel

private theorem check209 : check 209 = true := by decide +kernel

private theorem check210 : check 210 = true := by decide +kernel

private theorem check211 : check 211 = true := by decide +kernel

private theorem column212 : CheckedColumns 208 4 := by
  intro i
  fin_cases i
  · exact check208
  · exact check209
  · exact check210
  · exact check211

theorem through212 : CheckedColumns 0 212 := @joinColumns 0 208 4 through208 column212

end OppermannP2.HalfGreaves.CachedProfile.Family9600
