import OppermannP2.HalfGreavesFamily9600Column300

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check300 : check 300 = true := by decide +kernel

private theorem check301 : check 301 = true := by decide +kernel

private theorem check302 : check 302 = true := by decide +kernel

private theorem check303 : check 303 = true := by decide +kernel

private theorem column304 : CheckedColumns 300 4 := by
  intro i
  fin_cases i
  · exact check300
  · exact check301
  · exact check302
  · exact check303

theorem through304 : CheckedColumns 0 304 := @joinColumns 0 300 4 through300 column304

end OppermannP2.HalfGreaves.CachedProfile.Family9600
