import OppermannP2.HalfGreavesFamily9600Column72

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check72 : check 72 = true := by decide +kernel

private theorem check73 : check 73 = true := by decide +kernel

private theorem check74 : check 74 = true := by decide +kernel

private theorem check75 : check 75 = true := by decide +kernel

private theorem column76 : CheckedColumns 72 4 := by
  intro i
  fin_cases i
  · exact check72
  · exact check73
  · exact check74
  · exact check75

theorem through76 : CheckedColumns 0 76 := @joinColumns 0 72 4 through72 column76

end OppermannP2.HalfGreaves.CachedProfile.Family9600
