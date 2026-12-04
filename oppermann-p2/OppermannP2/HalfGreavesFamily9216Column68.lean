import OppermannP2.HalfGreavesFamily9216Column64

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check64 : checkBound bounds 10 17 20 64 = true := by
  decide +kernel

private theorem check65 : checkBound bounds 10 17 20 65 = true := by
  decide +kernel

private theorem check66 : checkBound bounds 10 17 20 66 = true := by
  decide +kernel

private theorem check67 : checkBound bounds 10 17 20 67 = true := by
  decide +kernel

private theorem column68 : CheckedColumns 64 4 := by
  intro i
  fin_cases i
  · exact check64
  · exact check65
  · exact check66
  · exact check67

theorem through68 : CheckedColumns 0 68 :=
  @joinColumns 0 64 4 through64 column68

end OppermannP2.HalfGreaves.FullExact.Family9216
