import OppermannP2.HalfGreavesMixed128Column256

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check256 : check 256 = true := by decide +kernel

private theorem check257 : check 257 = true := by decide +kernel

private theorem check258 : check 258 = true := by decide +kernel

private theorem check259 : check 259 = true := by decide +kernel

private theorem check260 : check 260 = true := by decide +kernel

private theorem check261 : check 261 = true := by decide +kernel

private theorem check262 : check 262 = true := by decide +kernel

private theorem check263 : check 263 = true := by decide +kernel

private theorem column264 : CheckedColumns 256 8 := by
  intro i
  fin_cases i
  · exact check256
  · exact check257
  · exact check258
  · exact check259
  · exact check260
  · exact check261
  · exact check262
  · exact check263

theorem through264 : CheckedColumns 0 264 := @joinColumns 0 256 8 through256 column264

end OppermannP2.HalfGreaves.MixedFamily.Family128
