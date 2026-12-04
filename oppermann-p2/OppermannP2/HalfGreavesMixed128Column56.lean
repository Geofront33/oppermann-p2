import OppermannP2.HalfGreavesMixed128Column48

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check48 : check 48 = true := by decide +kernel

private theorem check49 : check 49 = true := by decide +kernel

private theorem check50 : check 50 = true := by decide +kernel

private theorem check51 : check 51 = true := by decide +kernel

private theorem check52 : check 52 = true := by decide +kernel

private theorem check53 : check 53 = true := by decide +kernel

private theorem check54 : check 54 = true := by decide +kernel

private theorem check55 : check 55 = true := by decide +kernel

private theorem column56 : CheckedColumns 48 8 := by
  intro i
  fin_cases i
  · exact check48
  · exact check49
  · exact check50
  · exact check51
  · exact check52
  · exact check53
  · exact check54
  · exact check55

theorem through56 : CheckedColumns 0 56 := @joinColumns 0 48 8 through48 column56

end OppermannP2.HalfGreaves.MixedFamily.Family128
