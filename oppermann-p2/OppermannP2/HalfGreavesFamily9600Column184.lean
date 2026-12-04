import OppermannP2.HalfGreavesFamily9600Column180

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check180 : check 180 = true := by decide +kernel

private theorem check181 : check 181 = true := by decide +kernel

private theorem check182 : check 182 = true := by decide +kernel

private theorem check183 : check 183 = true := by decide +kernel

private theorem column184 : CheckedColumns 180 4 := by
  intro i
  fin_cases i
  · exact check180
  · exact check181
  · exact check182
  · exact check183

theorem through184 : CheckedColumns 0 184 := @joinColumns 0 180 4 through180 column184

end OppermannP2.HalfGreaves.CachedProfile.Family9600
