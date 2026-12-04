import OppermannP2.HalfGreavesMixed128Column136

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check136 : check 136 = true := by decide +kernel

private theorem check137 : check 137 = true := by decide +kernel

private theorem check138 : check 138 = true := by decide +kernel

private theorem check139 : check 139 = true := by decide +kernel

private theorem check140 : check 140 = true := by decide +kernel

private theorem check141 : check 141 = true := by decide +kernel

private theorem check142 : check 142 = true := by decide +kernel

private theorem check143 : check 143 = true := by decide +kernel

private theorem column144 : CheckedColumns 136 8 := by
  intro i
  fin_cases i
  · exact check136
  · exact check137
  · exact check138
  · exact check139
  · exact check140
  · exact check141
  · exact check142
  · exact check143

theorem through144 : CheckedColumns 0 144 := @joinColumns 0 136 8 through136 column144

end OppermannP2.HalfGreaves.MixedFamily.Family128
