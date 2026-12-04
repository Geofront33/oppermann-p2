import OppermannP2.HalfGreavesFamily9600Column232

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check232 : check 232 = true := by decide +kernel

private theorem check233 : check 233 = true := by decide +kernel

private theorem check234 : check 234 = true := by decide +kernel

private theorem check235 : check 235 = true := by decide +kernel

private theorem column236 : CheckedColumns 232 4 := by
  intro i
  fin_cases i
  · exact check232
  · exact check233
  · exact check234
  · exact check235

theorem through236 : CheckedColumns 0 236 := @joinColumns 0 232 4 through232 column236

end OppermannP2.HalfGreaves.CachedProfile.Family9600
