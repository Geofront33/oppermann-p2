import OppermannP2.HalfGreavesFamily9600Column4

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check4 : check 4 = true := by decide +kernel

private theorem check5 : check 5 = true := by decide +kernel

private theorem check6 : check 6 = true := by decide +kernel

private theorem check7 : check 7 = true := by decide +kernel

private theorem column8 : CheckedColumns 4 4 := by
  intro i
  fin_cases i
  · exact check4
  · exact check5
  · exact check6
  · exact check7

theorem through8 : CheckedColumns 0 8 := @joinColumns 0 4 4 through4 column8

end OppermannP2.HalfGreaves.CachedProfile.Family9600
