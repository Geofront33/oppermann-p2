import OppermannP2.HalfGreavesFamily9216Column144

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check144 : checkBound bounds 10 17 20 144 = true := by
  decide +kernel

private theorem check145 : checkBound bounds 10 17 20 145 = true := by
  decide +kernel

private theorem check146 : checkBound bounds 10 17 20 146 = true := by
  decide +kernel

private theorem check147 : checkBound bounds 10 17 20 147 = true := by
  decide +kernel

private theorem column148 : CheckedColumns 144 4 := by
  intro i
  fin_cases i
  · exact check144
  · exact check145
  · exact check146
  · exact check147

theorem through148 : CheckedColumns 0 148 :=
  @joinColumns 0 144 4 through144 column148

end OppermannP2.HalfGreaves.FullExact.Family9216
