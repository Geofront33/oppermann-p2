import OppermannP2.HalfGreavesFamily9600Column280

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check280 : check 280 = true := by decide +kernel

private theorem check281 : check 281 = true := by decide +kernel

private theorem check282 : check 282 = true := by decide +kernel

private theorem check283 : check 283 = true := by decide +kernel

private theorem column284 : CheckedColumns 280 4 := by
  intro i
  fin_cases i
  · exact check280
  · exact check281
  · exact check282
  · exact check283

theorem through284 : CheckedColumns 0 284 := @joinColumns 0 280 4 through280 column284

end OppermannP2.HalfGreaves.CachedProfile.Family9600
