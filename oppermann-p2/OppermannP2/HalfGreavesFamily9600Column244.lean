import OppermannP2.HalfGreavesFamily9600Column240

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check240 : check 240 = true := by decide +kernel

private theorem check241 : check 241 = true := by decide +kernel

private theorem check242 : check 242 = true := by decide +kernel

private theorem check243 : check 243 = true := by decide +kernel

private theorem column244 : CheckedColumns 240 4 := by
  intro i
  fin_cases i
  · exact check240
  · exact check241
  · exact check242
  · exact check243

theorem through244 : CheckedColumns 0 244 := @joinColumns 0 240 4 through240 column244

end OppermannP2.HalfGreaves.CachedProfile.Family9600
