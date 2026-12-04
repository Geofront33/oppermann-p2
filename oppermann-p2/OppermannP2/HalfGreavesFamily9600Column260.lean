import OppermannP2.HalfGreavesFamily9600Column256

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check256 : check 256 = true := by decide +kernel

private theorem check257 : check 257 = true := by decide +kernel

private theorem check258 : check 258 = true := by decide +kernel

private theorem check259 : check 259 = true := by decide +kernel

private theorem column260 : CheckedColumns 256 4 := by
  intro i
  fin_cases i
  · exact check256
  · exact check257
  · exact check258
  · exact check259

theorem through260 : CheckedColumns 0 260 := @joinColumns 0 256 4 through256 column260

end OppermannP2.HalfGreaves.CachedProfile.Family9600
