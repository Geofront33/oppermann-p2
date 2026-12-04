import OppermannP2.HalfGreavesFamily9600Column104

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check104 : check 104 = true := by decide +kernel

private theorem check105 : check 105 = true := by decide +kernel

private theorem check106 : check 106 = true := by decide +kernel

private theorem check107 : check 107 = true := by decide +kernel

private theorem column108 : CheckedColumns 104 4 := by
  intro i
  fin_cases i
  · exact check104
  · exact check105
  · exact check106
  · exact check107

theorem through108 : CheckedColumns 0 108 := @joinColumns 0 104 4 through104 column108

end OppermannP2.HalfGreaves.CachedProfile.Family9600
