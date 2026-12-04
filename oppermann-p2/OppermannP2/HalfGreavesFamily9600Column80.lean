import OppermannP2.HalfGreavesFamily9600Column76

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check76 : check 76 = true := by decide +kernel

private theorem check77 : check 77 = true := by decide +kernel

private theorem check78 : check 78 = true := by decide +kernel

private theorem check79 : check 79 = true := by decide +kernel

private theorem column80 : CheckedColumns 76 4 := by
  intro i
  fin_cases i
  · exact check76
  · exact check77
  · exact check78
  · exact check79

theorem through80 : CheckedColumns 0 80 := @joinColumns 0 76 4 through76 column80

end OppermannP2.HalfGreaves.CachedProfile.Family9600
