import OppermannP2.HalfGreavesFamily9600Column296

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check296 : check 296 = true := by decide +kernel

private theorem check297 : check 297 = true := by decide +kernel

private theorem check298 : check 298 = true := by decide +kernel

private theorem check299 : check 299 = true := by decide +kernel

private theorem column300 : CheckedColumns 296 4 := by
  intro i
  fin_cases i
  · exact check296
  · exact check297
  · exact check298
  · exact check299

theorem through300 : CheckedColumns 0 300 := @joinColumns 0 296 4 through296 column300

end OppermannP2.HalfGreaves.CachedProfile.Family9600
