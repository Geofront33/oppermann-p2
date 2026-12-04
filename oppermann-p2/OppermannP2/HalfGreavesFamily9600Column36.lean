import OppermannP2.HalfGreavesFamily9600Column32

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check32 : check 32 = true := by decide +kernel

private theorem check33 : check 33 = true := by decide +kernel

private theorem check34 : check 34 = true := by decide +kernel

private theorem check35 : check 35 = true := by decide +kernel

private theorem column36 : CheckedColumns 32 4 := by
  intro i
  fin_cases i
  · exact check32
  · exact check33
  · exact check34
  · exact check35

theorem through36 : CheckedColumns 0 36 := @joinColumns 0 32 4 through32 column36

end OppermannP2.HalfGreaves.CachedProfile.Family9600
