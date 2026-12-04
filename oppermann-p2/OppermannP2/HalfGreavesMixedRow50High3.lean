import OppermannP2.HalfGreavesMixedRow50High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow50

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high704 : highAcc rowCost 704 128 (258821791328, 272957040453) = (260897750172, 282241102006) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=88) (n:=16)
    (state:=(258821791328, 272957040453)) (result:=(260897750172, 282241102006)) (by decide) (by decide +kernel)

theorem throughHigh704 : highAcc rowCost 704 9344 (0,0) = (260897750172, 282241102006) :=
  @joinHigh rowCost 704 128 9216 (0,0) (258821791328, 272957040453) (260897750172, 282241102006) throughHigh832 high704

set_option maxHeartbeats 0 in
private theorem high576 : highAcc rowCost 576 128 (260897750172, 282241102006) = (263030197227, 291947182952) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=72) (n:=16)
    (state:=(260897750172, 282241102006)) (result:=(263030197227, 291947182952)) (by decide) (by decide +kernel)

theorem throughHigh576 : highAcc rowCost 576 9472 (0,0) = (263030197227, 291947182952) :=
  @joinHigh rowCost 576 128 9344 (0,0) (260897750172, 282241102006) (263030197227, 291947182952) throughHigh704 high576

set_option maxHeartbeats 0 in
private theorem high448 : highAcc rowCost 448 128 (263030197227, 291947182952) = (265215370535, 302109860332) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=56) (n:=16)
    (state:=(263030197227, 291947182952)) (result:=(265215370535, 302109860332)) (by decide) (by decide +kernel)

theorem throughHigh448 : highAcc rowCost 448 9600 (0,0) = (265215370535, 302109860332) :=
  @joinHigh rowCost 448 128 9472 (0,0) (263030197227, 291947182952) (265215370535, 302109860332) throughHigh576 high448

set_option maxHeartbeats 0 in
private theorem high320 : highAcc rowCost 320 128 (265215370535, 302109860332) = (267449799490, 312767718533) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=40) (n:=16)
    (state:=(265215370535, 302109860332)) (result:=(267449799490, 312767718533)) (by decide) (by decide +kernel)

theorem throughHigh320 : highAcc rowCost 320 9728 (0,0) = (267449799490, 312767718533) :=
  @joinHigh rowCost 320 128 9600 (0,0) (265215370535, 302109860332) (267449799490, 312767718533) throughHigh448 high320

set_option maxHeartbeats 0 in
private theorem high192 : highAcc rowCost 192 128 (267449799490, 312767718533) = (272660253535, 324025175610) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=24) (n:=16)
    (state:=(267449799490, 312767718533)) (result:=(272660253535, 324025175610)) (by decide) (by decide +kernel)

theorem throughHigh192 : highAcc rowCost 192 9856 (0,0) = (272660253535, 324025175610) :=
  @joinHigh rowCost 192 128 9728 (0,0) (267449799490, 312767718533) (272660253535, 324025175610) throughHigh320 high192

set_option maxHeartbeats 0 in
private theorem high64 : highAcc rowCost 64 128 (272660253535, 324025175610) = (281988788608, 336158516465) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=8) (n:=16)
    (state:=(272660253535, 324025175610)) (result:=(281988788608, 336158516465)) (by decide) (by decide +kernel)

theorem throughHigh64 : highAcc rowCost 64 9984 (0,0) = (281988788608, 336158516465) :=
  @joinHigh rowCost 64 128 9856 (0,0) (272660253535, 324025175610) (281988788608, 336158516465) throughHigh192 high64

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 64 (281988788608, 336158516465) = (287263297801, 342600642541) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=8)
    (state:=(281988788608, 336158516465)) (result:=(287263297801, 342600642541)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 10048 (0,0) = (287263297801, 342600642541) :=
  @joinHigh rowCost 0 64 9984 (0,0) (281988788608, 336158516465) (287263297801, 342600642541) throughHigh64 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow50
