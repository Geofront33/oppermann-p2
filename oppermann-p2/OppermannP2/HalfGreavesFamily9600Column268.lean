import OppermannP2.HalfGreavesFamily9600Column264

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check264 : check 264 = true := by decide +kernel

private theorem check265 : check 265 = true := by decide +kernel

private theorem check266 : check 266 = true := by decide +kernel

private theorem check267 : check 267 = true := by decide +kernel

private theorem column268 : CheckedColumns 264 4 := by
  intro i
  fin_cases i
  · exact check264
  · exact check265
  · exact check266
  · exact check267

theorem through268 : CheckedColumns 0 268 := @joinColumns 0 264 4 through264 column268

end OppermannP2.HalfGreaves.CachedProfile.Family9600
