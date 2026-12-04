import OppermannP2.HalfGreavesFamily9216Column20

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check20 : checkBound bounds 10 17 20 20 = true := by
  decide +kernel

private theorem check21 : checkBound bounds 10 17 20 21 = true := by
  decide +kernel

private theorem check22 : checkBound bounds 10 17 20 22 = true := by
  decide +kernel

private theorem check23 : checkBound bounds 10 17 20 23 = true := by
  decide +kernel

private theorem column24 : CheckedColumns 20 4 := by
  intro i
  fin_cases i
  · exact check20
  · exact check21
  · exact check22
  · exact check23

theorem through24 : CheckedColumns 0 24 :=
  @joinColumns 0 20 4 through20 column24

end OppermannP2.HalfGreaves.FullExact.Family9216
