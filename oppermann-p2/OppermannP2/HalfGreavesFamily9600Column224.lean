import OppermannP2.HalfGreavesFamily9600Column220

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check220 : check 220 = true := by decide +kernel

private theorem check221 : check 221 = true := by decide +kernel

private theorem check222 : check 222 = true := by decide +kernel

private theorem check223 : check 223 = true := by decide +kernel

private theorem column224 : CheckedColumns 220 4 := by
  intro i
  fin_cases i
  · exact check220
  · exact check221
  · exact check222
  · exact check223

theorem through224 : CheckedColumns 0 224 := @joinColumns 0 220 4 through220 column224

end OppermannP2.HalfGreaves.CachedProfile.Family9600
