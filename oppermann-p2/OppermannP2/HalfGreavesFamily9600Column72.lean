import OppermannP2.HalfGreavesFamily9600Column68

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check68 : check 68 = true := by decide +kernel

private theorem check69 : check 69 = true := by decide +kernel

private theorem check70 : check 70 = true := by decide +kernel

private theorem check71 : check 71 = true := by decide +kernel

private theorem column72 : CheckedColumns 68 4 := by
  intro i
  fin_cases i
  · exact check68
  · exact check69
  · exact check70
  · exact check71

theorem through72 : CheckedColumns 0 72 := @joinColumns 0 68 4 through68 column72

end OppermannP2.HalfGreaves.CachedProfile.Family9600
