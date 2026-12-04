import OppermannP2.HalfGreavesMixedRow48High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow48

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high576 : highAcc rowCost 576 128 (263734218474, 282142892501) = (265967514315, 291956041731) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=72) (n:=16)
    (state:=(263734218474, 282142892501)) (result:=(265967514315, 291956041731)) (by decide) (by decide +kernel)

theorem throughHigh576 : highAcc rowCost 576 9344 (0,0) = (265967514315, 291956041731) :=
  @joinHigh rowCost 576 128 9216 (0,0) (263734218474, 282142892501) (265967514315, 291956041731) throughHigh704 high576

set_option maxHeartbeats 0 in
private theorem high448 : highAcc rowCost 448 128 (265967514315, 291956041731) = (268254247440, 302233803035) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=56) (n:=16)
    (state:=(265967514315, 291956041731)) (result:=(268254247440, 302233803035)) (by decide) (by decide +kernel)

theorem throughHigh448 : highAcc rowCost 448 9472 (0,0) = (268254247440, 302233803035) :=
  @joinHigh rowCost 448 128 9344 (0,0) (265967514315, 291956041731) (268254247440, 302233803035) throughHigh576 high448

set_option maxHeartbeats 0 in
private theorem high320 : highAcc rowCost 320 128 (268254247440, 302233803035) = (270590834267, 313015428656) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=40) (n:=16)
    (state:=(268254247440, 302233803035)) (result:=(270590834267, 313015428656)) (by decide) (by decide +kernel)

theorem throughHigh320 : highAcc rowCost 320 9600 (0,0) = (270590834267, 313015428656) :=
  @joinHigh rowCost 320 128 9472 (0,0) (268254247440, 302233803035) (270590834267, 313015428656) throughHigh448 high320

set_option maxHeartbeats 0 in
private theorem high192 : highAcc rowCost 192 128 (270590834267, 313015428656) = (272973965098, 324344937076) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=24) (n:=16)
    (state:=(270590834267, 313015428656)) (result:=(272973965098, 324344937076)) (by decide) (by decide +kernel)

theorem throughHigh192 : highAcc rowCost 192 9728 (0,0) = (272973965098, 324344937076) :=
  @joinHigh rowCost 192 128 9600 (0,0) (270590834267, 313015428656) (272973965098, 324344937076) throughHigh320 high192

set_option maxHeartbeats 0 in
private theorem high64 : highAcc rowCost 64 128 (272973965098, 324344937076) = (282113269678, 336485729469) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=8) (n:=16)
    (state:=(272973965098, 324344937076)) (result:=(282113269678, 336485729469)) (by decide) (by decide +kernel)

theorem throughHigh64 : highAcc rowCost 64 9856 (0,0) = (282113269678, 336485729469) :=
  @joinHigh rowCost 64 128 9728 (0,0) (272973965098, 324344937076) (282113269678, 336485729469) throughHigh192 high64

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 64 (282113269678, 336485729469) = (287302882260, 342928745522) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=8)
    (state:=(282113269678, 336485729469)) (result:=(287302882260, 342928745522)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9920 (0,0) = (287302882260, 342928745522) :=
  @joinHigh rowCost 0 64 9856 (0,0) (282113269678, 336485729469) (287302882260, 342928745522) throughHigh64 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow48
