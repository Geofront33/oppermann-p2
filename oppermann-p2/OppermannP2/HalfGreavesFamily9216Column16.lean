import OppermannP2.HalfGreavesFamily9216Column12

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check12 : checkBound bounds 10 17 20 12 = true := by
  decide +kernel

private theorem check13 : checkBound bounds 10 17 20 13 = true := by
  decide +kernel

private theorem check14 : checkBound bounds 10 17 20 14 = true := by
  decide +kernel

private theorem check15 : checkBound bounds 10 17 20 15 = true := by
  decide +kernel

private theorem column16 : CheckedColumns 12 4 := by
  intro i
  fin_cases i
  · exact check12
  · exact check13
  · exact check14
  · exact check15

theorem through16 : CheckedColumns 0 16 :=
  @joinColumns 0 12 4 through12 column16

end OppermannP2.HalfGreaves.FullExact.Family9216
