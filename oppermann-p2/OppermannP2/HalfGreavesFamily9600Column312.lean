import OppermannP2.HalfGreavesFamily9600Column308

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check308 : check 308 = true := by decide +kernel

private theorem check309 : check 309 = true := by decide +kernel

private theorem check310 : check 310 = true := by decide +kernel

private theorem check311 : check 311 = true := by decide +kernel

private theorem column312 : CheckedColumns 308 4 := by
  intro i
  fin_cases i
  · exact check308
  · exact check309
  · exact check310
  · exact check311

theorem through312 : CheckedColumns 0 312 := @joinColumns 0 308 4 through308 column312

end OppermannP2.HalfGreaves.CachedProfile.Family9600
