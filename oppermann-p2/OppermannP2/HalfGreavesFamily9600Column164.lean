import OppermannP2.HalfGreavesFamily9600Column160

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check160 : check 160 = true := by decide +kernel

private theorem check161 : check 161 = true := by decide +kernel

private theorem check162 : check 162 = true := by decide +kernel

private theorem check163 : check 163 = true := by decide +kernel

private theorem column164 : CheckedColumns 160 4 := by
  intro i
  fin_cases i
  · exact check160
  · exact check161
  · exact check162
  · exact check163

theorem through164 : CheckedColumns 0 164 := @joinColumns 0 160 4 through160 column164

end OppermannP2.HalfGreaves.CachedProfile.Family9600
