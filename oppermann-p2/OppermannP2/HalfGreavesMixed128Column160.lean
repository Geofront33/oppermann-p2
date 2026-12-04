import OppermannP2.HalfGreavesMixed128Column152

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check152 : check 152 = true := by decide +kernel

private theorem check153 : check 153 = true := by decide +kernel

private theorem check154 : check 154 = true := by decide +kernel

private theorem check155 : check 155 = true := by decide +kernel

private theorem check156 : check 156 = true := by decide +kernel

private theorem check157 : check 157 = true := by decide +kernel

private theorem check158 : check 158 = true := by decide +kernel

private theorem check159 : check 159 = true := by decide +kernel

private theorem column160 : CheckedColumns 152 8 := by
  intro i
  fin_cases i
  · exact check152
  · exact check153
  · exact check154
  · exact check155
  · exact check156
  · exact check157
  · exact check158
  · exact check159

theorem through160 : CheckedColumns 0 160 := @joinColumns 0 152 8 through152 column160

end OppermannP2.HalfGreaves.MixedFamily.Family128
