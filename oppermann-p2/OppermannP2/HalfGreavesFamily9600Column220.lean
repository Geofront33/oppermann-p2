import OppermannP2.HalfGreavesFamily9600Column216

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check216 : check 216 = true := by decide +kernel

private theorem check217 : check 217 = true := by decide +kernel

private theorem check218 : check 218 = true := by decide +kernel

private theorem check219 : check 219 = true := by decide +kernel

private theorem column220 : CheckedColumns 216 4 := by
  intro i
  fin_cases i
  · exact check216
  · exact check217
  · exact check218
  · exact check219

theorem through220 : CheckedColumns 0 220 := @joinColumns 0 216 4 through216 column220

end OppermannP2.HalfGreaves.CachedProfile.Family9600
