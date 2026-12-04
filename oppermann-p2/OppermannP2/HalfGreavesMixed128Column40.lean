import OppermannP2.HalfGreavesMixed128Column32

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check32 : check 32 = true := by decide +kernel

private theorem check33 : check 33 = true := by decide +kernel

private theorem check34 : check 34 = true := by decide +kernel

private theorem check35 : check 35 = true := by decide +kernel

private theorem check36 : check 36 = true := by decide +kernel

private theorem check37 : check 37 = true := by decide +kernel

private theorem check38 : check 38 = true := by decide +kernel

private theorem check39 : check 39 = true := by decide +kernel

private theorem column40 : CheckedColumns 32 8 := by
  intro i
  fin_cases i
  · exact check32
  · exact check33
  · exact check34
  · exact check35
  · exact check36
  · exact check37
  · exact check38
  · exact check39

theorem through40 : CheckedColumns 0 40 := @joinColumns 0 32 8 through32 column40

end OppermannP2.HalfGreaves.MixedFamily.Family128
