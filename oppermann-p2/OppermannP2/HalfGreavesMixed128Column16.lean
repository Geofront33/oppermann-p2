import OppermannP2.HalfGreavesMixed128Column8

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check8 : check 8 = true := by decide +kernel

private theorem check9 : check 9 = true := by decide +kernel

private theorem check10 : check 10 = true := by decide +kernel

private theorem check11 : check 11 = true := by decide +kernel

private theorem check12 : check 12 = true := by decide +kernel

private theorem check13 : check 13 = true := by decide +kernel

private theorem check14 : check 14 = true := by decide +kernel

private theorem check15 : check 15 = true := by decide +kernel

private theorem column16 : CheckedColumns 8 8 := by
  intro i
  fin_cases i
  · exact check8
  · exact check9
  · exact check10
  · exact check11
  · exact check12
  · exact check13
  · exact check14
  · exact check15

theorem through16 : CheckedColumns 0 16 := @joinColumns 0 8 8 through8 column16

end OppermannP2.HalfGreaves.MixedFamily.Family128
