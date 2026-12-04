import OppermannP2.HalfGreavesMixed128Data

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check0 : check 0 = true := by decide +kernel

private theorem check1 : check 1 = true := by decide +kernel

private theorem check2 : check 2 = true := by decide +kernel

private theorem check3 : check 3 = true := by decide +kernel

private theorem check4 : check 4 = true := by decide +kernel

private theorem check5 : check 5 = true := by decide +kernel

private theorem check6 : check 6 = true := by decide +kernel

private theorem check7 : check 7 = true := by decide +kernel

private theorem column8 : CheckedColumns 0 8 := by
  intro i
  fin_cases i
  · exact check0
  · exact check1
  · exact check2
  · exact check3
  · exact check4
  · exact check5
  · exact check6
  · exact check7

theorem through8 : CheckedColumns 0 8 := column8

end OppermannP2.HalfGreaves.MixedFamily.Family128
