import OppermannP2.HalfGreavesFamily9600Column108

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check108 : check 108 = true := by decide +kernel

private theorem check109 : check 109 = true := by decide +kernel

private theorem check110 : check 110 = true := by decide +kernel

private theorem check111 : check 111 = true := by decide +kernel

private theorem column112 : CheckedColumns 108 4 := by
  intro i
  fin_cases i
  · exact check108
  · exact check109
  · exact check110
  · exact check111

theorem through112 : CheckedColumns 0 112 := @joinColumns 0 108 4 through108 column112

end OppermannP2.HalfGreaves.CachedProfile.Family9600
