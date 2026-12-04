import OppermannP2.HalfGreavesFamily9600Column52

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check52 : check 52 = true := by decide +kernel

private theorem check53 : check 53 = true := by decide +kernel

private theorem check54 : check 54 = true := by decide +kernel

private theorem check55 : check 55 = true := by decide +kernel

private theorem column56 : CheckedColumns 52 4 := by
  intro i
  fin_cases i
  · exact check52
  · exact check53
  · exact check54
  · exact check55

theorem through56 : CheckedColumns 0 56 := @joinColumns 0 52 4 through52 column56

end OppermannP2.HalfGreaves.CachedProfile.Family9600
