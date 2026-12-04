import OppermannP2.HalfGreavesMixedRow42High5

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (271577489943, 319073305501) = (278945755011, 330841575430) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=16) (n:=16)
    (state:=(271577489943, 319073305501)) (result:=(278945755011, 330841575430)) (by decide) (by decide +kernel)

theorem throughHigh128 : highAcc rowCost 128 9344 (0,0) = (278945755011, 330841575430) :=
  @joinHigh rowCost 128 128 9216 (0,0) (271577489943, 319073305501) (278945755011, 330841575430) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (278945755011, 330841575430) = (288073797664, 343516236488) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=16)
    (state:=(278945755011, 330841575430)) (result:=(288073797664, 343516236488)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9472 (0,0) = (288073797664, 343516236488) :=
  @joinHigh rowCost 0 128 9344 (0,0) (278945755011, 330841575430) (288073797664, 343516236488) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
