import OppermannP2.HalfGreavesMixed128Column248

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check248 : check 248 = true := by decide +kernel

private theorem check249 : check 249 = true := by decide +kernel

private theorem check250 : check 250 = true := by decide +kernel

private theorem check251 : check 251 = true := by decide +kernel

private theorem check252 : check 252 = true := by decide +kernel

private theorem check253 : check 253 = true := by decide +kernel

private theorem check254 : check 254 = true := by decide +kernel

private theorem check255 : check 255 = true := by decide +kernel

private theorem column256 : CheckedColumns 248 8 := by
  intro i
  fin_cases i
  · exact check248
  · exact check249
  · exact check250
  · exact check251
  · exact check252
  · exact check253
  · exact check254
  · exact check255

theorem through256 : CheckedColumns 0 256 := @joinColumns 0 248 8 through248 column256

end OppermannP2.HalfGreaves.MixedFamily.Family128
