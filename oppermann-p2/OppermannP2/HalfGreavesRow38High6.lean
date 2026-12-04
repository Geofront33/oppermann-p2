import OppermannP2.HalfGreavesRow38High5

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (221396306555, 54112367922) = (223042014005, 57405660168) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 3200 (0,0) = (223042014005, 57405660168) :=
  @joinHigh rowCost 5760 128 3072 (0,0) (221396306555, 54112367922) (223042014005, 57405660168) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (223042014005, 57405660168) = (224612514852, 60772596257) := by decide +kernel

theorem throughHigh5632 : highAcc rowCost 5632 3328 (0,0) = (224612514852, 60772596257) :=
  @joinHigh rowCost 5632 128 3200 (0,0) (223042014005, 57405660168) (224612514852, 60772596257) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (224612514852, 60772596257) = (226113296577, 64214417790) := by decide +kernel

theorem throughHigh5504 : highAcc rowCost 5504 3456 (0,0) = (226113296577, 64214417790) :=
  @joinHigh rowCost 5504 128 3328 (0,0) (224612514852, 60772596257) (226113296577, 64214417790) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (226113296577, 64214417790) = (227546603546, 67732242989) := by decide +kernel

theorem throughHigh5376 : highAcc rowCost 5376 3584 (0,0) = (227546603546, 67732242989) :=
  @joinHigh rowCost 5376 128 3456 (0,0) (226113296577, 64214417790) (227546603546, 67732242989) throughHigh5504 high5376

end OppermannP2.HalfGreaves.MixedPhysical.Row38
