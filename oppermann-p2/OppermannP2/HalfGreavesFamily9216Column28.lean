import OppermannP2.HalfGreavesFamily9216Column24

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check24 : checkBound bounds 10 17 20 24 = true := by
  decide +kernel

private theorem check25 : checkBound bounds 10 17 20 25 = true := by
  decide +kernel

private theorem check26 : checkBound bounds 10 17 20 26 = true := by
  decide +kernel

private theorem check27 : checkBound bounds 10 17 20 27 = true := by
  decide +kernel

private theorem column28 : CheckedColumns 24 4 := by
  intro i
  fin_cases i
  · exact check24
  · exact check25
  · exact check26
  · exact check27

theorem through28 : CheckedColumns 0 28 :=
  @joinColumns 0 24 4 through24 column28

end OppermannP2.HalfGreaves.FullExact.Family9216
