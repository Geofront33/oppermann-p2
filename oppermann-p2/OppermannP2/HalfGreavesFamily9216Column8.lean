import OppermannP2.HalfGreavesFamily9216Column4

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check4 : checkBound bounds 10 17 20 4 = true := by
  decide +kernel

private theorem check5 : checkBound bounds 10 17 20 5 = true := by
  decide +kernel

private theorem check6 : checkBound bounds 10 17 20 6 = true := by
  decide +kernel

private theorem check7 : checkBound bounds 10 17 20 7 = true := by
  decide +kernel

private theorem column8 : CheckedColumns 4 4 := by
  intro i
  fin_cases i
  · exact check4
  · exact check5
  · exact check6
  · exact check7

theorem through8 : CheckedColumns 0 8 :=
  @joinColumns 0 4 4 through4 column8

end OppermannP2.HalfGreaves.FullExact.Family9216
