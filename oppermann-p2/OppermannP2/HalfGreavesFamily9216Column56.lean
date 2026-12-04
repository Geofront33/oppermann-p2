import OppermannP2.HalfGreavesFamily9216Column52

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check52 : checkBound bounds 10 17 20 52 = true := by
  decide +kernel

private theorem check53 : checkBound bounds 10 17 20 53 = true := by
  decide +kernel

private theorem check54 : checkBound bounds 10 17 20 54 = true := by
  decide +kernel

private theorem check55 : checkBound bounds 10 17 20 55 = true := by
  decide +kernel

private theorem column56 : CheckedColumns 52 4 := by
  intro i
  fin_cases i
  · exact check52
  · exact check53
  · exact check54
  · exact check55

theorem through56 : CheckedColumns 0 56 :=
  @joinColumns 0 52 4 through52 column56

end OppermannP2.HalfGreaves.FullExact.Family9216
