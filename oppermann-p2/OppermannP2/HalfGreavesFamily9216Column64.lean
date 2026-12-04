import OppermannP2.HalfGreavesFamily9216Column60

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check60 : checkBound bounds 10 17 20 60 = true := by
  decide +kernel

private theorem check61 : checkBound bounds 10 17 20 61 = true := by
  decide +kernel

private theorem check62 : checkBound bounds 10 17 20 62 = true := by
  decide +kernel

private theorem check63 : checkBound bounds 10 17 20 63 = true := by
  decide +kernel

private theorem column64 : CheckedColumns 60 4 := by
  intro i
  fin_cases i
  · exact check60
  · exact check61
  · exact check62
  · exact check63

theorem through64 : CheckedColumns 0 64 :=
  @joinColumns 0 60 4 through60 column64

end OppermannP2.HalfGreaves.FullExact.Family9216
