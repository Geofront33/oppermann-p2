import OppermannP2.HalfGreavesFamily9600Column16

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check16 : check 16 = true := by decide +kernel

private theorem check17 : check 17 = true := by decide +kernel

private theorem check18 : check 18 = true := by decide +kernel

private theorem check19 : check 19 = true := by decide +kernel

private theorem column20 : CheckedColumns 16 4 := by
  intro i
  fin_cases i
  · exact check16
  · exact check17
  · exact check18
  · exact check19

theorem through20 : CheckedColumns 0 20 := @joinColumns 0 16 4 through16 column20

end OppermannP2.HalfGreaves.CachedProfile.Family9600
