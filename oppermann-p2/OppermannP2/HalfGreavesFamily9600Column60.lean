import OppermannP2.HalfGreavesFamily9600Column56

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check56 : check 56 = true := by decide +kernel

private theorem check57 : check 57 = true := by decide +kernel

private theorem check58 : check 58 = true := by decide +kernel

private theorem check59 : check 59 = true := by decide +kernel

private theorem column60 : CheckedColumns 56 4 := by
  intro i
  fin_cases i
  · exact check56
  · exact check57
  · exact check58
  · exact check59

theorem through60 : CheckedColumns 0 60 := @joinColumns 0 56 4 through56 column60

end OppermannP2.HalfGreaves.CachedProfile.Family9600
