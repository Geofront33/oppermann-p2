import OppermannP2.HalfGreavesFamily9216Column152

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check152 : checkBound bounds 10 17 20 152 = true := by
  decide +kernel

private theorem check153 : checkBound bounds 10 17 20 153 = true := by
  decide +kernel

private theorem check154 : checkBound bounds 10 17 20 154 = true := by
  decide +kernel

private theorem check155 : checkBound bounds 10 17 20 155 = true := by
  decide +kernel

private theorem column156 : CheckedColumns 152 4 := by
  intro i
  fin_cases i
  · exact check152
  · exact check153
  · exact check154
  · exact check155

theorem through156 : CheckedColumns 0 156 :=
  @joinColumns 0 152 4 through152 column156

end OppermannP2.HalfGreaves.FullExact.Family9216
