import OppermannP2.HalfGreavesMixed128Column96

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check96 : check 96 = true := by decide +kernel

private theorem check97 : check 97 = true := by decide +kernel

private theorem check98 : check 98 = true := by decide +kernel

private theorem check99 : check 99 = true := by decide +kernel

private theorem check100 : check 100 = true := by decide +kernel

private theorem check101 : check 101 = true := by decide +kernel

private theorem check102 : check 102 = true := by decide +kernel

private theorem check103 : check 103 = true := by decide +kernel

private theorem column104 : CheckedColumns 96 8 := by
  intro i
  fin_cases i
  · exact check96
  · exact check97
  · exact check98
  · exact check99
  · exact check100
  · exact check101
  · exact check102
  · exact check103

theorem through104 : CheckedColumns 0 104 := @joinColumns 0 96 8 through96 column104

end OppermannP2.HalfGreaves.MixedFamily.Family128
