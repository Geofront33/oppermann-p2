import OppermannP2.HalfGreavesMixed128Column56

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check56 : check 56 = true := by decide +kernel

private theorem check57 : check 57 = true := by decide +kernel

private theorem check58 : check 58 = true := by decide +kernel

private theorem check59 : check 59 = true := by decide +kernel

private theorem check60 : check 60 = true := by decide +kernel

private theorem check61 : check 61 = true := by decide +kernel

private theorem check62 : check 62 = true := by decide +kernel

private theorem check63 : check 63 = true := by decide +kernel

private theorem column64 : CheckedColumns 56 8 := by
  intro i
  fin_cases i
  · exact check56
  · exact check57
  · exact check58
  · exact check59
  · exact check60
  · exact check61
  · exact check62
  · exact check63

theorem through64 : CheckedColumns 0 64 := @joinColumns 0 56 8 through56 column64

end OppermannP2.HalfGreaves.MixedFamily.Family128
