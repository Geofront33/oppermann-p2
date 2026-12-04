import OppermannP2.HalfGreavesFamily9600Column212

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check212 : check 212 = true := by decide +kernel

private theorem check213 : check 213 = true := by decide +kernel

private theorem check214 : check 214 = true := by decide +kernel

private theorem check215 : check 215 = true := by decide +kernel

private theorem column216 : CheckedColumns 212 4 := by
  intro i
  fin_cases i
  · exact check212
  · exact check213
  · exact check214
  · exact check215

theorem through216 : CheckedColumns 0 216 := @joinColumns 0 212 4 through212 column216

end OppermannP2.HalfGreaves.CachedProfile.Family9600
