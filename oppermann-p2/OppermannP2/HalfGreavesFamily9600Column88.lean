import OppermannP2.HalfGreavesFamily9600Column84

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check84 : check 84 = true := by decide +kernel

private theorem check85 : check 85 = true := by decide +kernel

private theorem check86 : check 86 = true := by decide +kernel

private theorem check87 : check 87 = true := by decide +kernel

private theorem column88 : CheckedColumns 84 4 := by
  intro i
  fin_cases i
  · exact check84
  · exact check85
  · exact check86
  · exact check87

theorem through88 : CheckedColumns 0 88 := @joinColumns 0 84 4 through84 column88

end OppermannP2.HalfGreaves.CachedProfile.Family9600
