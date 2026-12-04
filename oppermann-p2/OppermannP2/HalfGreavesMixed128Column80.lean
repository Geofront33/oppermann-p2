import OppermannP2.HalfGreavesMixed128Column72

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check72 : check 72 = true := by decide +kernel

private theorem check73 : check 73 = true := by decide +kernel

private theorem check74 : check 74 = true := by decide +kernel

private theorem check75 : check 75 = true := by decide +kernel

private theorem check76 : check 76 = true := by decide +kernel

private theorem check77 : check 77 = true := by decide +kernel

private theorem check78 : check 78 = true := by decide +kernel

private theorem check79 : check 79 = true := by decide +kernel

private theorem column80 : CheckedColumns 72 8 := by
  intro i
  fin_cases i
  · exact check72
  · exact check73
  · exact check74
  · exact check75
  · exact check76
  · exact check77
  · exact check78
  · exact check79

theorem through80 : CheckedColumns 0 80 := @joinColumns 0 72 8 through72 column80

end OppermannP2.HalfGreaves.MixedFamily.Family128
