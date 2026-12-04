import OppermannP2.HalfGreavesFamily9216Column244

namespace OppermannP2.HalfGreaves.FullExact.Family9216

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check244 : checkBound bounds 10 17 20 244 = true := by
  decide +kernel

private theorem check245 : checkBound bounds 10 17 20 245 = true := by
  decide +kernel

private theorem check246 : checkBound bounds 10 17 20 246 = true := by
  decide +kernel

private theorem check247 : checkBound bounds 10 17 20 247 = true := by
  decide +kernel

private theorem column248 : CheckedColumns 244 4 := by
  intro i
  fin_cases i
  · exact check244
  · exact check245
  · exact check246
  · exact check247

theorem through248 : CheckedColumns 0 248 :=
  @joinColumns 0 244 4 through244 column248

end OppermannP2.HalfGreaves.FullExact.Family9216
