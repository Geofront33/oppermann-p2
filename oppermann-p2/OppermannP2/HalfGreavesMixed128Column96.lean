import OppermannP2.HalfGreavesMixed128Column88

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check88 : check 88 = true := by decide +kernel

private theorem check89 : check 89 = true := by decide +kernel

private theorem check90 : check 90 = true := by decide +kernel

private theorem check91 : check 91 = true := by decide +kernel

private theorem check92 : check 92 = true := by decide +kernel

private theorem check93 : check 93 = true := by decide +kernel

private theorem check94 : check 94 = true := by decide +kernel

private theorem check95 : check 95 = true := by decide +kernel

private theorem column96 : CheckedColumns 88 8 := by
  intro i
  fin_cases i
  · exact check88
  · exact check89
  · exact check90
  · exact check91
  · exact check92
  · exact check93
  · exact check94
  · exact check95

theorem through96 : CheckedColumns 0 96 := @joinColumns 0 88 8 through88 column96

end OppermannP2.HalfGreaves.MixedFamily.Family128
