import OppermannP2.HalfGreavesFamily9600Data

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check0 : check 0 = true := by decide +kernel

private theorem check1 : check 1 = true := by decide +kernel

private theorem check2 : check 2 = true := by decide +kernel

private theorem check3 : check 3 = true := by decide +kernel

private theorem column4 : CheckedColumns 0 4 := by
  intro i
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3

theorem through4 : CheckedColumns 0 4 := column4

end OppermannP2.HalfGreaves.CachedProfile.Family9600
