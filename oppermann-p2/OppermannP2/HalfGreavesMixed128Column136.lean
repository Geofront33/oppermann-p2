import OppermannP2.HalfGreavesMixed128Column128

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check128 : check 128 = true := by decide +kernel

private theorem check129 : check 129 = true := by decide +kernel

private theorem check130 : check 130 = true := by decide +kernel

private theorem check131 : check 131 = true := by decide +kernel

private theorem check132 : check 132 = true := by decide +kernel

private theorem check133 : check 133 = true := by decide +kernel

private theorem check134 : check 134 = true := by decide +kernel

private theorem check135 : check 135 = true := by decide +kernel

private theorem column136 : CheckedColumns 128 8 := by
  intro i
  fin_cases i
  · exact check128
  · exact check129
  · exact check130
  · exact check131
  · exact check132
  · exact check133
  · exact check134
  · exact check135

theorem through136 : CheckedColumns 0 136 := @joinColumns 0 128 8 through128 column136

end OppermannP2.HalfGreaves.MixedFamily.Family128
