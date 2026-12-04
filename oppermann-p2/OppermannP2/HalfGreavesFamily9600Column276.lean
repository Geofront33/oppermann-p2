import OppermannP2.HalfGreavesFamily9600Column272

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check272 : check 272 = true := by decide +kernel

private theorem check273 : check 273 = true := by decide +kernel

private theorem check274 : check 274 = true := by decide +kernel

private theorem check275 : check 275 = true := by decide +kernel

private theorem column276 : CheckedColumns 272 4 := by
  intro i
  fin_cases i
  · exact check272
  · exact check273
  · exact check274
  · exact check275

theorem through276 : CheckedColumns 0 276 := @joinColumns 0 272 4 through272 column276

end OppermannP2.HalfGreaves.CachedProfile.Family9600
