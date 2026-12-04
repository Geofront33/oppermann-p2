import OppermannP2.HalfGreavesMixed128Column40

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check40 : check 40 = true := by decide +kernel

private theorem check41 : check 41 = true := by decide +kernel

private theorem check42 : check 42 = true := by decide +kernel

private theorem check43 : check 43 = true := by decide +kernel

private theorem check44 : check 44 = true := by decide +kernel

private theorem check45 : check 45 = true := by decide +kernel

private theorem check46 : check 46 = true := by decide +kernel

private theorem check47 : check 47 = true := by decide +kernel

private theorem column48 : CheckedColumns 40 8 := by
  intro i
  fin_cases i
  · exact check40
  · exact check41
  · exact check42
  · exact check43
  · exact check44
  · exact check45
  · exact check46
  · exact check47

theorem through48 : CheckedColumns 0 48 := @joinColumns 0 40 8 through40 column48

end OppermannP2.HalfGreaves.MixedFamily.Family128
