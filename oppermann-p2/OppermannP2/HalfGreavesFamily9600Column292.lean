import OppermannP2.HalfGreavesFamily9600Column288

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check288 : check 288 = true := by decide +kernel

private theorem check289 : check 289 = true := by decide +kernel

private theorem check290 : check 290 = true := by decide +kernel

private theorem check291 : check 291 = true := by decide +kernel

private theorem column292 : CheckedColumns 288 4 := by
  intro i
  fin_cases i
  · exact check288
  · exact check289
  · exact check290
  · exact check291

theorem through292 : CheckedColumns 0 292 := @joinColumns 0 288 4 through288 column292

end OppermannP2.HalfGreaves.CachedProfile.Family9600
