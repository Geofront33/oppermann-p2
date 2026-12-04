import OppermannP2.HalfGreavesMixed64Column336

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check336 : check 336 = true := by decide +kernel

private theorem check337 : check 337 = true := by decide +kernel

private theorem check338 : check 338 = true := by decide +kernel

private theorem check339 : check 339 = true := by decide +kernel

private theorem check340 : check 340 = true := by decide +kernel

private theorem check341 : check 341 = true := by decide +kernel

private theorem column342 : CheckedColumns 336 6 := by
  intro i
  fin_cases i
  · exact check336
  · exact check337
  · exact check338
  · exact check339
  · exact check340
  · exact check341

theorem through342 : CheckedColumns 0 342 := @joinColumns 0 336 6 through336 column342

end OppermannP2.HalfGreaves.MixedFamily.Family64
