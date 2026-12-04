import OppermannP2.HalfGreavesMixed128Column160

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check160 : check 160 = true := by decide +kernel

private theorem check161 : check 161 = true := by decide +kernel

private theorem check162 : check 162 = true := by decide +kernel

private theorem check163 : check 163 = true := by decide +kernel

private theorem check164 : check 164 = true := by decide +kernel

private theorem check165 : check 165 = true := by decide +kernel

private theorem check166 : check 166 = true := by decide +kernel

private theorem check167 : check 167 = true := by decide +kernel

private theorem column168 : CheckedColumns 160 8 := by
  intro i
  fin_cases i
  · exact check160
  · exact check161
  · exact check162
  · exact check163
  · exact check164
  · exact check165
  · exact check166
  · exact check167

theorem through168 : CheckedColumns 0 168 := @joinColumns 0 160 8 through160 column168

end OppermannP2.HalfGreaves.MixedFamily.Family128
