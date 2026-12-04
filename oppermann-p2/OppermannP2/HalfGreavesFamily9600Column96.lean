import OppermannP2.HalfGreavesFamily9600Column92

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check92 : check 92 = true := by decide +kernel

private theorem check93 : check 93 = true := by decide +kernel

private theorem check94 : check 94 = true := by decide +kernel

private theorem check95 : check 95 = true := by decide +kernel

private theorem column96 : CheckedColumns 92 4 := by
  intro i
  fin_cases i
  · exact check92
  · exact check93
  · exact check94
  · exact check95

theorem through96 : CheckedColumns 0 96 := @joinColumns 0 92 4 through92 column96

end OppermannP2.HalfGreaves.CachedProfile.Family9600
