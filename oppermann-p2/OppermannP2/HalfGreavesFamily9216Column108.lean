import OppermannP2.HalfGreavesFamily9216Column104

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check104 : checkBound bounds 10 17 20 104 = true := by
  decide +kernel

private theorem check105 : checkBound bounds 10 17 20 105 = true := by
  decide +kernel

private theorem check106 : checkBound bounds 10 17 20 106 = true := by
  decide +kernel

private theorem check107 : checkBound bounds 10 17 20 107 = true := by
  decide +kernel

private theorem column108 : CheckedColumns 104 4 := by
  intro i
  fin_cases i
  · exact check104
  · exact check105
  · exact check106
  · exact check107

theorem through108 : CheckedColumns 0 108 :=
  @joinColumns 0 104 4 through104 column108

end OppermannP2.HalfGreaves.FullExact.Family9216
