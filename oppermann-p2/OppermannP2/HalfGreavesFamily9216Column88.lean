import OppermannP2.HalfGreavesFamily9216Column84

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check84 : checkBound bounds 10 17 20 84 = true := by
  decide +kernel

private theorem check85 : checkBound bounds 10 17 20 85 = true := by
  decide +kernel

private theorem check86 : checkBound bounds 10 17 20 86 = true := by
  decide +kernel

private theorem check87 : checkBound bounds 10 17 20 87 = true := by
  decide +kernel

private theorem column88 : CheckedColumns 84 4 := by
  intro i
  fin_cases i
  · exact check84
  · exact check85
  · exact check86
  · exact check87

theorem through88 : CheckedColumns 0 88 :=
  @joinColumns 0 84 4 through84 column88

end OppermannP2.HalfGreaves.FullExact.Family9216
