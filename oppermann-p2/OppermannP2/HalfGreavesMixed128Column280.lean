import OppermannP2.HalfGreavesMixed128Column272

namespace OppermannP2.HalfGreaves.MixedFamily.Family128

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check272 : check 272 = true := by decide +kernel

private theorem check273 : check 273 = true := by decide +kernel

private theorem check274 : check 274 = true := by decide +kernel

private theorem check275 : check 275 = true := by decide +kernel

private theorem check276 : check 276 = true := by decide +kernel

private theorem check277 : check 277 = true := by decide +kernel

private theorem check278 : check 278 = true := by decide +kernel

private theorem check279 : check 279 = true := by decide +kernel

private theorem column280 : CheckedColumns 272 8 := by
  intro i
  fin_cases i
  · exact check272
  · exact check273
  · exact check274
  · exact check275
  · exact check276
  · exact check277
  · exact check278
  · exact check279

theorem through280 : CheckedColumns 0 280 := @joinColumns 0 272 8 through272 column280

end OppermannP2.HalfGreaves.MixedFamily.Family128
