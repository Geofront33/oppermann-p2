import OppermannP2.HalfGreavesFamily9600Column196

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check196 : check 196 = true := by decide +kernel

private theorem check197 : check 197 = true := by decide +kernel

private theorem check198 : check 198 = true := by decide +kernel

private theorem check199 : check 199 = true := by decide +kernel

private theorem column200 : CheckedColumns 196 4 := by
  intro i
  fin_cases i
  · exact check196
  · exact check197
  · exact check198
  · exact check199

theorem through200 : CheckedColumns 0 200 := @joinColumns 0 196 4 through196 column200

end OppermannP2.HalfGreaves.CachedProfile.Family9600
