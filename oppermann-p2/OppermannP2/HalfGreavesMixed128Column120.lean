import OppermannP2.HalfGreavesMixed128Column112

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check112 : check 112 = true := by decide +kernel

private theorem check113 : check 113 = true := by decide +kernel

private theorem check114 : check 114 = true := by decide +kernel

private theorem check115 : check 115 = true := by decide +kernel

private theorem check116 : check 116 = true := by decide +kernel

private theorem check117 : check 117 = true := by decide +kernel

private theorem check118 : check 118 = true := by decide +kernel

private theorem check119 : check 119 = true := by decide +kernel

private theorem column120 : CheckedColumns 112 8 := by
  intro i
  fin_cases i
  · exact check112
  · exact check113
  · exact check114
  · exact check115
  · exact check116
  · exact check117
  · exact check118
  · exact check119

theorem through120 : CheckedColumns 0 120 := @joinColumns 0 112 8 through112 column120

end OppermannP2.HalfGreaves.MixedFamily.Family128
