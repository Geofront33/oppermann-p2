import OppermannP2.HalfGreavesFamily9600Column116

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check116 : check 116 = true := by decide +kernel

private theorem check117 : check 117 = true := by decide +kernel

private theorem check118 : check 118 = true := by decide +kernel

private theorem check119 : check 119 = true := by decide +kernel

private theorem column120 : CheckedColumns 116 4 := by
  intro i
  fin_cases i
  · exact check116
  · exact check117
  · exact check118
  · exact check119

theorem through120 : CheckedColumns 0 120 := @joinColumns 0 116 4 through116 column120

end OppermannP2.HalfGreaves.CachedProfile.Family9600
