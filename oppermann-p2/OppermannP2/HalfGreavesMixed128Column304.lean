import OppermannP2.HalfGreavesMixed128Column296

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check296 : check 296 = true := by decide +kernel

private theorem check297 : check 297 = true := by decide +kernel

private theorem check298 : check 298 = true := by decide +kernel

private theorem check299 : check 299 = true := by decide +kernel

private theorem check300 : check 300 = true := by decide +kernel

private theorem check301 : check 301 = true := by decide +kernel

private theorem check302 : check 302 = true := by decide +kernel

private theorem check303 : check 303 = true := by decide +kernel

private theorem column304 : CheckedColumns 296 8 := by
  intro i
  fin_cases i
  · exact check296
  · exact check297
  · exact check298
  · exact check299
  · exact check300
  · exact check301
  · exact check302
  · exact check303

theorem through304 : CheckedColumns 0 304 := @joinColumns 0 296 8 through296 column304

end OppermannP2.HalfGreaves.MixedFamily.Family128
