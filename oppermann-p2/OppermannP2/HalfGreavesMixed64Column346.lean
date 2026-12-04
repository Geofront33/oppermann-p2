import OppermannP2.HalfGreavesMixed64Column344

namespace OppermannP2.HalfGreaves.MixedFamily.Family64

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000


private theorem check344 : check 344 = true := by decide +kernel

private theorem check345 : check 345 = true := by decide +kernel

private theorem column346 : CheckedColumns 344 2 := by
  intro i
  fin_cases i
  · exact check344
  · exact check345

theorem through346 : CheckedColumns 0 346 := @joinColumns 0 344 2 through344 column346

end OppermannP2.HalfGreaves.MixedFamily.Family64
