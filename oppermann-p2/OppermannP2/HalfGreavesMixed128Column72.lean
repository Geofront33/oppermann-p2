import OppermannP2.HalfGreavesMixed128Column64

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check64 : check 64 = true := by decide +kernel

private theorem check65 : check 65 = true := by decide +kernel

private theorem check66 : check 66 = true := by decide +kernel

private theorem check67 : check 67 = true := by decide +kernel

private theorem check68 : check 68 = true := by decide +kernel

private theorem check69 : check 69 = true := by decide +kernel

private theorem check70 : check 70 = true := by decide +kernel

private theorem check71 : check 71 = true := by decide +kernel

private theorem column72 : CheckedColumns 64 8 := by
  intro i
  fin_cases i
  · exact check64
  · exact check65
  · exact check66
  · exact check67
  · exact check68
  · exact check69
  · exact check70
  · exact check71

theorem through72 : CheckedColumns 0 72 := @joinColumns 0 64 8 through64 column72

end OppermannP2.HalfGreaves.MixedFamily.Family128
