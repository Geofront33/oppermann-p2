import OppermannP2.HalfGreavesRow38High7

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (232923644376, 82595872514) = (234298179995, 86523019116) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 4224 (0,0) = (234298179995, 86523019116) :=
  @joinHigh rowCost 4736 128 4096 (0,0) (232923644376, 82595872514) (234298179995, 86523019116) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (234298179995, 86523019116) = (235694619818, 90541284039) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 4352 (0,0) = (235694619818, 90541284039) :=
  @joinHigh rowCost 4608 128 4224 (0,0) (234298179995, 86523019116) (235694619818, 90541284039) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (235694619818, 90541284039) = (237101546458, 94653736563) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 4480 (0,0) = (237101546458, 94653736563) :=
  @joinHigh rowCost 4480 128 4352 (0,0) (235694619818, 90541284039) (237101546458, 94653736563) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (237101546458, 94653736563) = (238473946009, 98863427091) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 4608 (0,0) = (238473946009, 98863427091) :=
  @joinHigh rowCost 4352 128 4480 (0,0) (237101546458, 94653736563) (238473946009, 98863427091) throughHigh4480 high4352

end OppermannP2.HalfGreaves.MixedPhysical.Row38
