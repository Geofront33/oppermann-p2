import OppermannP2.HalfGreavesFamily9600Column224

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check224 : check 224 = true := by decide +kernel

private theorem check225 : check 225 = true := by decide +kernel

private theorem check226 : check 226 = true := by decide +kernel

private theorem check227 : check 227 = true := by decide +kernel

private theorem column228 : CheckedColumns 224 4 := by
  intro i
  fin_cases i
  · exact check224
  · exact check225
  · exact check226
  · exact check227

theorem through228 : CheckedColumns 0 228 := @joinColumns 0 224 4 through224 column228

end OppermannP2.HalfGreaves.CachedProfile.Family9600
