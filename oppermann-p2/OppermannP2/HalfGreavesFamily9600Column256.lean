import OppermannP2.HalfGreavesFamily9600Column252

namespace OppermannP2.HalfGreaves.CachedProfile.Family9600

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check252 : check 252 = true := by decide +kernel

private theorem check253 : check 253 = true := by decide +kernel

private theorem check254 : check 254 = true := by decide +kernel

private theorem check255 : check 255 = true := by decide +kernel

private theorem column256 : CheckedColumns 252 4 := by
  intro i
  fin_cases i
  · exact check252
  · exact check253
  · exact check254
  · exact check255

theorem through256 : CheckedColumns 0 256 := @joinColumns 0 252 4 through252 column256

end OppermannP2.HalfGreaves.CachedProfile.Family9600
