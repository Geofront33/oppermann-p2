import OppermannP2.HalfGreavesFamily9600Column204

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check204 : check 204 = true := by decide +kernel

private theorem check205 : check 205 = true := by decide +kernel

private theorem check206 : check 206 = true := by decide +kernel

private theorem check207 : check 207 = true := by decide +kernel

private theorem column208 : CheckedColumns 204 4 := by
  intro i
  fin_cases i
  · exact check204
  · exact check205
  · exact check206
  · exact check207

theorem through208 : CheckedColumns 0 208 := @joinColumns 0 204 4 through204 column208

end OppermannP2.HalfGreaves.CachedProfile.Family9600
