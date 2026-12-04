import OppermannP2.HalfGreavesMixed128Column120

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check120 : check 120 = true := by decide +kernel

private theorem check121 : check 121 = true := by decide +kernel

private theorem check122 : check 122 = true := by decide +kernel

private theorem check123 : check 123 = true := by decide +kernel

private theorem check124 : check 124 = true := by decide +kernel

private theorem check125 : check 125 = true := by decide +kernel

private theorem check126 : check 126 = true := by decide +kernel

private theorem check127 : check 127 = true := by decide +kernel

private theorem column128 : CheckedColumns 120 8 := by
  intro i
  fin_cases i
  · exact check120
  · exact check121
  · exact check122
  · exact check123
  · exact check124
  · exact check125
  · exact check126
  · exact check127

theorem through128 : CheckedColumns 0 128 := @joinColumns 0 120 8 through120 column128

end OppermannP2.HalfGreaves.MixedFamily.Family128
