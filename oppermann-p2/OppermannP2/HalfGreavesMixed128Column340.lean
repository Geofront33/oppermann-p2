import OppermannP2.HalfGreavesMixed128Column336

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check336 : check 336 = true := by decide +kernel

private theorem check337 : check 337 = true := by decide +kernel

private theorem check338 : check 338 = true := by decide +kernel

private theorem check339 : check 339 = true := by decide +kernel

private theorem column340 : CheckedColumns 336 4 := by
  intro i
  fin_cases i
  · exact check336
  · exact check337
  · exact check338
  · exact check339

theorem through340 : CheckedColumns 0 340 := @joinColumns 0 336 4 through336 column340

end OppermannP2.HalfGreaves.MixedFamily.Family128
