import OppermannP2.HalfGreavesSeventhHigh8

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (361422339152, 272950814097) = (364478837713, 287766386194) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 4736 (0,0) = (364478837713, 287766386194) :=
  @joinHigh rowCost 256 128 4608 (0,0) (361422339152, 272950814097) (364478837713, 287766386194) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (364478837713, 287766386194) = (367920922006, 303346879478) := by decide +kernel

theorem throughHigh128 : highAcc rowCost 128 4864 (0,0) = (367920922006, 303346879478) :=
  @joinHigh rowCost 128 128 4736 (0,0) (364478837713, 287766386194) (367920922006, 303346879478) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (367920922006, 303346879478) = (372209175410, 319797427413) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 4992 (0,0) = (372209175410, 319797427413) :=
  @joinHigh rowCost 0 128 4864 (0,0) (367920922006, 303346879478) (372209175410, 319797427413) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Seventh
