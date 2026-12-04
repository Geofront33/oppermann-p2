import OppermannP2.HalfGreavesMixed128Column16

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check16 : check 16 = true := by decide +kernel

private theorem check17 : check 17 = true := by decide +kernel

private theorem check18 : check 18 = true := by decide +kernel

private theorem check19 : check 19 = true := by decide +kernel

private theorem check20 : check 20 = true := by decide +kernel

private theorem check21 : check 21 = true := by decide +kernel

private theorem check22 : check 22 = true := by decide +kernel

private theorem check23 : check 23 = true := by decide +kernel

private theorem column24 : CheckedColumns 16 8 := by
  intro i
  fin_cases i
  · exact check16
  · exact check17
  · exact check18
  · exact check19
  · exact check20
  · exact check21
  · exact check22
  · exact check23

theorem through24 : CheckedColumns 0 24 := @joinColumns 0 16 8 through16 column24

end OppermannP2.HalfGreaves.MixedFamily.Family128
