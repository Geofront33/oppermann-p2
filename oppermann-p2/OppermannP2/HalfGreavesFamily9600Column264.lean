import OppermannP2.HalfGreavesFamily9600Column260

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check260 : check 260 = true := by decide +kernel

private theorem check261 : check 261 = true := by decide +kernel

private theorem check262 : check 262 = true := by decide +kernel

private theorem check263 : check 263 = true := by decide +kernel

private theorem column264 : CheckedColumns 260 4 := by
  intro i
  fin_cases i
  · exact check260
  · exact check261
  · exact check262
  · exact check263

theorem through264 : CheckedColumns 0 264 := @joinColumns 0 260 4 through260 column264

end OppermannP2.HalfGreaves.CachedProfile.Family9600
