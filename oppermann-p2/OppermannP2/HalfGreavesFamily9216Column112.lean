import OppermannP2.HalfGreavesFamily9216Column108

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check108 : checkBound bounds 10 17 20 108 = true := by
  decide +kernel

private theorem check109 : checkBound bounds 10 17 20 109 = true := by
  decide +kernel

private theorem check110 : checkBound bounds 10 17 20 110 = true := by
  decide +kernel

private theorem check111 : checkBound bounds 10 17 20 111 = true := by
  decide +kernel

private theorem column112 : CheckedColumns 108 4 := by
  intro i
  fin_cases i
  · exact check108
  · exact check109
  · exact check110
  · exact check111

theorem through112 : CheckedColumns 0 112 :=
  @joinColumns 0 108 4 through108 column112

end OppermannP2.HalfGreaves.FullExact.Family9216
