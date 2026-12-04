import OppermannP2.HalfGreavesFamily9600Column268

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check268 : check 268 = true := by decide +kernel

private theorem check269 : check 269 = true := by decide +kernel

private theorem check270 : check 270 = true := by decide +kernel

private theorem check271 : check 271 = true := by decide +kernel

private theorem column272 : CheckedColumns 268 4 := by
  intro i
  fin_cases i
  · exact check268
  · exact check269
  · exact check270
  · exact check271

theorem through272 : CheckedColumns 0 272 := @joinColumns 0 268 4 through268 column272

end OppermannP2.HalfGreaves.CachedProfile.Family9600
