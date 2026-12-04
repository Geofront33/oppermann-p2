import OppermannP2.HalfGreavesMixedRow41High5

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (279438168840, 331173147663) = (288322361107, 343861626048) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=16)
    (state:=(279438168840, 331173147663)) (result:=(288322361107, 343861626048)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9344 (0,0) = (288322361107, 343861626048) :=
  @joinHigh rowCost 0 128 9216 (0,0) (279438168840, 331173147663) (288322361107, 343861626048) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
