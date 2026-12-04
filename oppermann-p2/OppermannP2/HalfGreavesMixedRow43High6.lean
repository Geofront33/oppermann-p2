import OppermannP2.HalfGreavesMixedRow43High5

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (264918299400, 308164372399) = (270885070133, 319140095733) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=32) (n:=16)
    (state:=(264918299400, 308164372399)) (result:=(270885070133, 319140095733)) (by decide) (by decide +kernel)

theorem throughHigh256 : highAcc rowCost 256 9344 (0,0) = (270885070133, 319140095733) :=
  @joinHigh rowCost 256 128 9216 (0,0) (264918299400, 308164372399) (270885070133, 319140095733) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (270885070133, 319140095733) = (278517467863, 330887174474) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=16) (n:=16)
    (state:=(270885070133, 319140095733)) (result:=(278517467863, 330887174474)) (by decide) (by decide +kernel)

theorem throughHigh128 : highAcc rowCost 128 9472 (0,0) = (278517467863, 330887174474) :=
  @joinHigh rowCost 128 128 9344 (0,0) (270885070133, 319140095733) (278517467863, 330887174474) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (278517467863, 330887174474) = (287873834499, 343550381638) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=16)
    (state:=(278517467863, 330887174474)) (result:=(287873834499, 343550381638)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9600 (0,0) = (287873834499, 343550381638) :=
  @joinHigh rowCost 0 128 9472 (0,0) (278517467863, 330887174474) (287873834499, 343550381638) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
