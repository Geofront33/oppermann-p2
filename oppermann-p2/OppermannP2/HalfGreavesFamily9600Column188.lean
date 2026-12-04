import OppermannP2.HalfGreavesFamily9600Column184

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check184 : check 184 = true := by decide +kernel

private theorem check185 : check 185 = true := by decide +kernel

private theorem check186 : check 186 = true := by decide +kernel

private theorem check187 : check 187 = true := by decide +kernel

private theorem column188 : CheckedColumns 184 4 := by
  intro i
  fin_cases i
  · exact check184
  · exact check185
  · exact check186
  · exact check187

theorem through188 : CheckedColumns 0 188 := @joinColumns 0 184 4 through184 column188

end OppermannP2.HalfGreaves.CachedProfile.Family9600
