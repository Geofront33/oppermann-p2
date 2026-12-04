import OppermannP2.HalfGreavesMixedRow47High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow47

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (265066209477, 286659626023) = (267310784589, 296708501690) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=64) (n:=16)
    (state:=(265066209477, 286659626023)) (result:=(267310784589, 296708501690)) (by decide) (by decide +kernel)

theorem throughHigh512 : highAcc rowCost 512 9344 (0,0) = (267310784589, 296708501690) :=
  @joinHigh rowCost 512 128 9216 (0,0) (265066209477, 286659626023) (267310784589, 296708501690) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (267310784589, 296708501690) = (269609066871, 307240801600) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=48) (n:=16)
    (state:=(267310784589, 296708501690)) (result:=(269609066871, 307240801600)) (by decide) (by decide +kernel)

theorem throughHigh384 : highAcc rowCost 384 9472 (0,0) = (269609066871, 307240801600) :=
  @joinHigh rowCost 384 128 9344 (0,0) (267310784589, 296708501690) (269609066871, 307240801600) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (269609066871, 307240801600) = (271957454642, 318298127002) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=32) (n:=16)
    (state:=(269609066871, 307240801600)) (result:=(271957454642, 318298127002)) (by decide) (by decide +kernel)

theorem throughHigh256 : highAcc rowCost 256 9600 (0,0) = (271957454642, 318298127002) :=
  @joinHigh rowCost 256 128 9472 (0,0) (269609066871, 307240801600) (271957454642, 318298127002) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (271957454642, 318298127002) = (277464877952, 329993605913) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=16) (n:=16)
    (state:=(271957454642, 318298127002)) (result:=(277464877952, 329993605913)) (by decide) (by decide +kernel)

theorem throughHigh128 : highAcc rowCost 128 9728 (0,0) = (277464877952, 329993605913) :=
  @joinHigh rowCost 128 128 9600 (0,0) (271957454642, 318298127002) (277464877952, 329993605913) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (277464877952, 329993605913) = (287334764552, 342626987233) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=16)
    (state:=(277464877952, 329993605913)) (result:=(287334764552, 342626987233)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9856 (0,0) = (287334764552, 342626987233) :=
  @joinHigh rowCost 0 128 9728 (0,0) (277464877952, 329993605913) (287334764552, 342626987233) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow47
