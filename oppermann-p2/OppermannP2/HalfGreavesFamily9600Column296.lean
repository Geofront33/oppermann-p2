import OppermannP2.HalfGreavesFamily9600Column292

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check292 : check 292 = true := by decide +kernel

private theorem check293 : check 293 = true := by decide +kernel

private theorem check294 : check 294 = true := by decide +kernel

private theorem check295 : check 295 = true := by decide +kernel

private theorem column296 : CheckedColumns 292 4 := by
  intro i
  fin_cases i
  · exact check292
  · exact check293
  · exact check294
  · exact check295

theorem through296 : CheckedColumns 0 296 := @joinColumns 0 292 4 through292 column296

end OppermannP2.HalfGreaves.CachedProfile.Family9600
