import OppermannP2.HalfGreavesFamily9600Column12

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check12 : check 12 = true := by decide +kernel

private theorem check13 : check 13 = true := by decide +kernel

private theorem check14 : check 14 = true := by decide +kernel

private theorem check15 : check 15 = true := by decide +kernel

private theorem column16 : CheckedColumns 12 4 := by
  intro i
  fin_cases i
  · exact check12
  · exact check13
  · exact check14
  · exact check15

theorem through16 : CheckedColumns 0 16 := @joinColumns 0 12 4 through12 column16

end OppermannP2.HalfGreaves.CachedProfile.Family9600
