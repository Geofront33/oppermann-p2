import OppermannP2.HalfGreavesRow37Column312

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check312 : check 312 = true := by decide +kernel

private theorem check313 : check 313 = true := by decide +kernel

private theorem check314 : check 314 = true := by decide +kernel

private theorem check315 : check 315 = true := by decide +kernel

private theorem column316 : CheckedColumns 312 4 := by
  intro i
  fin_cases i
  · exact check312
  · exact check313
  · exact check314
  · exact check315

theorem through316 : CheckedColumns 0 316 := @joinColumns 0 312 4 through312 column316

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
