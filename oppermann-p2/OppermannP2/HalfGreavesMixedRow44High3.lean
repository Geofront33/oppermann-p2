import OppermannP2.HalfGreavesMixedRow44High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow44

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high320 : highAcc rowCost 320 128 (271768060818, 301656288595) = (274186369362, 312580223228) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=40) (n:=16)
    (state:=(271768060818, 301656288595)) (result:=(274186369362, 312580223228)) (by decide) (by decide +kernel)

theorem throughHigh320 : highAcc rowCost 320 9344 (0,0) = (274186369362, 312580223228) :=
  @joinHigh rowCost 320 128 9216 (0,0) (271768060818, 301656288595) (274186369362, 312580223228) throughHigh448 high320

set_option maxHeartbeats 0 in
private theorem high192 : highAcc rowCost 192 128 (274186369362, 312580223228) = (276655650532, 324061478614) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=24) (n:=16)
    (state:=(274186369362, 312580223228)) (result:=(276655650532, 324061478614)) (by decide) (by decide +kernel)

theorem throughHigh192 : highAcc rowCost 192 9472 (0,0) = (276655650532, 324061478614) :=
  @joinHigh rowCost 192 128 9344 (0,0) (274186369362, 312580223228) (276655650532, 324061478614) throughHigh320 high192

set_option maxHeartbeats 0 in
private theorem high64 : highAcc rowCost 64 128 (276655650532, 324061478614) = (282480396278, 336222782079) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=8) (n:=16)
    (state:=(276655650532, 324061478614)) (result:=(282480396278, 336222782079)) (by decide) (by decide +kernel)

theorem throughHigh64 : highAcc rowCost 64 9600 (0,0) = (282480396278, 336222782079) :=
  @joinHigh rowCost 64 128 9472 (0,0) (276655650532, 324061478614) (282480396278, 336222782079) throughHigh192 high64

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 64 (282480396278, 336222782079) = (287483615896, 342669895737) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=8)
    (state:=(282480396278, 336222782079)) (result:=(287483615896, 342669895737)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9664 (0,0) = (287483615896, 342669895737) :=
  @joinHigh rowCost 0 64 9600 (0,0) (282480396278, 336222782079) (287483615896, 342669895737) throughHigh64 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow44
