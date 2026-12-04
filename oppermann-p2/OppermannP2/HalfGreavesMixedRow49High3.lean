import OppermannP2.HalfGreavesMixedRow49High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow49

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (260115900285, 277231875865) = (262202238923, 286732068171) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=80) (n:=16)
    (state:=(260115900285, 277231875865)) (result:=(262202238923, 286732068171)) (by decide) (by decide +kernel)

theorem throughHigh640 : highAcc rowCost 640 9344 (0,0) = (262202238923, 286732068171) :=
  @joinHigh rowCost 640 128 9216 (0,0) (260115900285, 277231875865) (262202238923, 286732068171) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (262202238923, 286732068171) = (264345348213, 296670803981) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=64) (n:=16)
    (state:=(262202238923, 286732068171)) (result:=(264345348213, 296670803981)) (by decide) (by decide +kernel)

theorem throughHigh512 : highAcc rowCost 512 9472 (0,0) = (264345348213, 296670803981) :=
  @joinHigh rowCost 512 128 9344 (0,0) (262202238923, 286732068171) (264345348213, 296670803981) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (264345348213, 296670803981) = (266541447387, 307084646278) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=48) (n:=16)
    (state:=(264345348213, 296670803981)) (result:=(266541447387, 307084646278)) (by decide) (by decide +kernel)

theorem throughHigh384 : highAcc rowCost 384 9600 (0,0) = (266541447387, 307084646278) :=
  @joinHigh rowCost 384 128 9472 (0,0) (264345348213, 296670803981) (266541447387, 307084646278) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (266541447387, 307084646278) = (268787048488, 318014489901) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=32) (n:=16)
    (state:=(266541447387, 307084646278)) (result:=(268787048488, 318014489901)) (by decide) (by decide +kernel)

theorem throughHigh256 : highAcc rowCost 256 9728 (0,0) = (268787048488, 318014489901) :=
  @joinHigh rowCost 256 128 9600 (0,0) (266541447387, 307084646278) (268787048488, 318014489901) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (268787048488, 318014489901) = (277227627168, 329697602717) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=16) (n:=16)
    (state:=(268787048488, 318014489901)) (result:=(277227627168, 329697602717)) (by decide) (by decide +kernel)

theorem throughHigh128 : highAcc rowCost 128 9856 (0,0) = (277227627168, 329697602717) :=
  @joinHigh rowCost 128 128 9728 (0,0) (268787048488, 318014489901) (277227627168, 329697602717) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (277227627168, 329697602717) = (287279186445, 342326551986) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=16)
    (state:=(277227627168, 329697602717)) (result:=(287279186445, 342326551986)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9984 (0,0) = (287279186445, 342326551986) :=
  @joinHigh rowCost 0 128 9856 (0,0) (277227627168, 329697602717) (287279186445, 342326551986) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow49
