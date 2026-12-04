import OppermannP2.HalfGreavesFamily9600Column276

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check276 : check 276 = true := by decide +kernel

private theorem check277 : check 277 = true := by decide +kernel

private theorem check278 : check 278 = true := by decide +kernel

private theorem check279 : check 279 = true := by decide +kernel

private theorem column280 : CheckedColumns 276 4 := by
  intro i
  fin_cases i
  · exact check276
  · exact check277
  · exact check278
  · exact check279

theorem through280 : CheckedColumns 0 280 := @joinColumns 0 276 4 through276 column280

end OppermannP2.HalfGreaves.CachedProfile.Family9600
