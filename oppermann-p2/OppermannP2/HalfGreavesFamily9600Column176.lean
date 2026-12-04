import OppermannP2.HalfGreavesFamily9600Column172

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check172 : check 172 = true := by decide +kernel

private theorem check173 : check 173 = true := by decide +kernel

private theorem check174 : check 174 = true := by decide +kernel

private theorem check175 : check 175 = true := by decide +kernel

private theorem column176 : CheckedColumns 172 4 := by
  intro i
  fin_cases i
  · exact check172
  · exact check173
  · exact check174
  · exact check175

theorem through176 : CheckedColumns 0 176 := @joinColumns 0 172 4 through172 column176

end OppermannP2.HalfGreaves.CachedProfile.Family9600
