import OppermannP2.HalfGreavesMixedRow46High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow46

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high448 : highAcc rowCost 448 128 (269008994211, 291958908695) = (271402751399, 302355875558) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=56) (n:=16)
    (state:=(269008994211, 291958908695)) (result:=(271402751399, 302355875558)) (by decide) (by decide +kernel)

theorem throughHigh448 : highAcc rowCost 448 9344 (0,0) = (271402751399, 302355875558) :=
  @joinHigh rowCost 448 128 9216 (0,0) (269008994211, 291958908695) (271402751399, 302355875558) throughHigh576 high448

set_option maxHeartbeats 0 in
private theorem high320 : highAcc rowCost 320 128 (271402751399, 302355875558) = (273846963725, 313265773642) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=40) (n:=16)
    (state:=(271402751399, 302355875558)) (result:=(273846963725, 313265773642)) (by decide) (by decide +kernel)

theorem throughHigh320 : highAcc rowCost 320 9472 (0,0) = (273846963725, 313265773642) :=
  @joinHigh rowCost 320 128 9344 (0,0) (271402751399, 302355875558) (273846963725, 313265773642) throughHigh448 high320

set_option maxHeartbeats 0 in
private theorem high192 : highAcc rowCost 192 128 (273846963725, 313265773642) = (276338206769, 324733400058) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=24) (n:=16)
    (state:=(273846963725, 313265773642)) (result:=(276338206769, 324733400058)) (by decide) (by decide +kernel)

theorem throughHigh192 : highAcc rowCost 192 9600 (0,0) = (276338206769, 324733400058) :=
  @joinHigh rowCost 192 128 9472 (0,0) (273846963725, 313265773642) (276338206769, 324733400058) throughHigh320 high192

set_option maxHeartbeats 0 in
private theorem high64 : highAcc rowCost 64 128 (276338206769, 324733400058) = (282275925083, 336883455256) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=8) (n:=16)
    (state:=(276338206769, 324733400058)) (result:=(282275925083, 336883455256)) (by decide) (by decide +kernel)

theorem throughHigh64 : highAcc rowCost 64 9728 (0,0) = (282275925083, 336883455256) :=
  @joinHigh rowCost 64 128 9600 (0,0) (276338206769, 324733400058) (282275925083, 336883455256) throughHigh192 high64

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 64 (282275925083, 336883455256) = (287375233891, 343328108929) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=8)
    (state:=(282275925083, 336883455256)) (result:=(287375233891, 343328108929)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9792 (0,0) = (287375233891, 343328108929) :=
  @joinHigh rowCost 0 64 9728 (0,0) (282275925083, 336883455256) (287375233891, 343328108929) throughHigh64 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow46
