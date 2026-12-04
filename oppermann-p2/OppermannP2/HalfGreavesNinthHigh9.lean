import OppermannP2.HalfGreavesNinthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (349948614099, 250532777270) = (352534997658, 263793425205) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 4736 (0,0) = (352534997658, 263793425205) :=
  @joinHigh rowCost 512 128 4608 (0,0) (349948614099, 250532777270) (352534997658, 263793425205) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (352534997658, 263793425205) = (354256448595, 277651197449) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 4864 (0,0) = (354256448595, 277651197449) :=
  @joinHigh rowCost 384 128 4736 (0,0) (352534997658, 263793425205) (354256448595, 277651197449) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (354256448595, 277651197449) = (356821596623, 292164140502) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 4992 (0,0) = (356821596623, 292164140502) :=
  @joinHigh rowCost 256 128 4864 (0,0) (354256448595, 277651197449) (356821596623, 292164140502) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (356821596623, 292164140502) = (359632542304, 307404220649) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 5120 (0,0) = (359632542304, 307404220649) :=
  @joinHigh rowCost 128 128 4992 (0,0) (356821596623, 292164140502) (359632542304, 307404220649) throughHigh256 high128

end OppermannP2.HalfGreaves.Reduced.Ninth
