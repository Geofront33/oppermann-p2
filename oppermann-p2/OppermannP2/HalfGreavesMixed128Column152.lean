import OppermannP2.HalfGreavesMixed128Column144

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check144 : check 144 = true := by decide +kernel

private theorem check145 : check 145 = true := by decide +kernel

private theorem check146 : check 146 = true := by decide +kernel

private theorem check147 : check 147 = true := by decide +kernel

private theorem check148 : check 148 = true := by decide +kernel

private theorem check149 : check 149 = true := by decide +kernel

private theorem check150 : check 150 = true := by decide +kernel

private theorem check151 : check 151 = true := by decide +kernel

private theorem column152 : CheckedColumns 144 8 := by
  intro i
  fin_cases i
  · exact check144
  · exact check145
  · exact check146
  · exact check147
  · exact check148
  · exact check149
  · exact check150
  · exact check151

theorem through152 : CheckedColumns 0 152 := @joinColumns 0 144 8 through144 column152

end OppermannP2.HalfGreaves.MixedFamily.Family128
