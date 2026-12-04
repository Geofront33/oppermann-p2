import OppermannP2.HalfGreavesMixed128Column80

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check80 : check 80 = true := by decide +kernel

private theorem check81 : check 81 = true := by decide +kernel

private theorem check82 : check 82 = true := by decide +kernel

private theorem check83 : check 83 = true := by decide +kernel

private theorem check84 : check 84 = true := by decide +kernel

private theorem check85 : check 85 = true := by decide +kernel

private theorem check86 : check 86 = true := by decide +kernel

private theorem check87 : check 87 = true := by decide +kernel

private theorem column88 : CheckedColumns 80 8 := by
  intro i
  fin_cases i
  · exact check80
  · exact check81
  · exact check82
  · exact check83
  · exact check84
  · exact check85
  · exact check86
  · exact check87

theorem through88 : CheckedColumns 0 88 := @joinColumns 0 80 8 through80 column88

end OppermannP2.HalfGreaves.MixedFamily.Family128
