import OppermannP2.HalfGreavesFamily9600Column304

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check304 : check 304 = true := by decide +kernel

private theorem check305 : check 305 = true := by decide +kernel

private theorem check306 : check 306 = true := by decide +kernel

private theorem check307 : check 307 = true := by decide +kernel

private theorem column308 : CheckedColumns 304 4 := by
  intro i
  fin_cases i
  · exact check304
  · exact check305
  · exact check306
  · exact check307

theorem through308 : CheckedColumns 0 308 := @joinColumns 0 304 4 through304 column308

end OppermannP2.HalfGreaves.CachedProfile.Family9600
