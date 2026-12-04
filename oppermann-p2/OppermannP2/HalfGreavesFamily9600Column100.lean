import OppermannP2.HalfGreavesFamily9600Column96

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check96 : check 96 = true := by decide +kernel

private theorem check97 : check 97 = true := by decide +kernel

private theorem check98 : check 98 = true := by decide +kernel

private theorem check99 : check 99 = true := by decide +kernel

private theorem column100 : CheckedColumns 96 4 := by
  intro i
  fin_cases i
  · exact check96
  · exact check97
  · exact check98
  · exact check99

theorem through100 : CheckedColumns 0 100 := @joinColumns 0 96 4 through96 column100

end OppermannP2.HalfGreaves.CachedProfile.Family9600
