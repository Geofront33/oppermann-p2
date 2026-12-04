import OppermannP2.HalfGreavesFamily9600Column284

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check284 : check 284 = true := by decide +kernel

private theorem check285 : check 285 = true := by decide +kernel

private theorem check286 : check 286 = true := by decide +kernel

private theorem check287 : check 287 = true := by decide +kernel

private theorem column288 : CheckedColumns 284 4 := by
  intro i
  fin_cases i
  · exact check284
  · exact check285
  · exact check286
  · exact check287

theorem through288 : CheckedColumns 0 288 := @joinColumns 0 284 4 through284 column288

end OppermannP2.HalfGreaves.CachedProfile.Family9600
