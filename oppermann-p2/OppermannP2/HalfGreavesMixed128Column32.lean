import OppermannP2.HalfGreavesMixed128Column24

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check24 : check 24 = true := by decide +kernel

private theorem check25 : check 25 = true := by decide +kernel

private theorem check26 : check 26 = true := by decide +kernel

private theorem check27 : check 27 = true := by decide +kernel

private theorem check28 : check 28 = true := by decide +kernel

private theorem check29 : check 29 = true := by decide +kernel

private theorem check30 : check 30 = true := by decide +kernel

private theorem check31 : check 31 = true := by decide +kernel

private theorem column32 : CheckedColumns 24 8 := by
  intro i
  fin_cases i
  · exact check24
  · exact check25
  · exact check26
  · exact check27
  · exact check28
  · exact check29
  · exact check30
  · exact check31

theorem through32 : CheckedColumns 0 32 := @joinColumns 0 24 8 through24 column32

end OppermannP2.HalfGreaves.MixedFamily.Family128
