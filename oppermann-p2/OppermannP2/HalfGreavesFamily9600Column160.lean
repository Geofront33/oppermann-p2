import OppermannP2.HalfGreavesFamily9600Column156

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check156 : check 156 = true := by decide +kernel

private theorem check157 : check 157 = true := by decide +kernel

private theorem check158 : check 158 = true := by decide +kernel

private theorem check159 : check 159 = true := by decide +kernel

private theorem column160 : CheckedColumns 156 4 := by
  intro i
  fin_cases i
  · exact check156
  · exact check157
  · exact check158
  · exact check159

theorem through160 : CheckedColumns 0 160 := @joinColumns 0 156 4 through156 column160

end OppermannP2.HalfGreaves.CachedProfile.Family9600
