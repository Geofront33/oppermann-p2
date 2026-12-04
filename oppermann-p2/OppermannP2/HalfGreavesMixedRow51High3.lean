import OppermannP2.HalfGreavesMixedRow51High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow51

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (257540495331, 268791038659) = (259606177152, 277867007960) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=96) (n:=16)
    (state:=(257540495331, 268791038659)) (result:=(259606177152, 277867007960)) (by decide) (by decide +kernel)

theorem throughHigh768 : highAcc rowCost 768 9344 (0,0) = (259606177152, 277867007960) :=
  @joinHigh rowCost 768 128 9216 (0,0) (257540495331, 268791038659) (259606177152, 277867007960) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (259606177152, 277867007960) = (261728067538, 287349370047) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=80) (n:=16)
    (state:=(259606177152, 277867007960)) (result:=(261728067538, 287349370047)) (by decide) (by decide +kernel)

theorem throughHigh640 : highAcc rowCost 640 9472 (0,0) = (261728067538, 287349370047) :=
  @joinHigh rowCost 640 128 9344 (0,0) (259606177152, 277867007960) (261728067538, 287349370047) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (261728067538, 287349370047) = (263902423156, 297270858877) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=64) (n:=16)
    (state:=(261728067538, 287349370047)) (result:=(263902423156, 297270858877)) (by decide) (by decide +kernel)

theorem throughHigh512 : highAcc rowCost 512 9600 (0,0) = (263902423156, 297270858877) :=
  @joinHigh rowCost 512 128 9472 (0,0) (261728067538, 287349370047) (263902423156, 297270858877) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (263902423156, 297270858877) = (266125790582, 307667920864) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=48) (n:=16)
    (state:=(263902423156, 297270858877)) (result:=(266125790582, 307667920864)) (by decide) (by decide +kernel)

theorem throughHigh384 : highAcc rowCost 384 9728 (0,0) = (266125790582, 307667920864) :=
  @joinHigh rowCost 384 128 9600 (0,0) (263902423156, 297270858877) (266125790582, 307667920864) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (266125790582, 307667920864) = (268394945197, 318581332234) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=32) (n:=16)
    (state:=(266125790582, 307667920864)) (result:=(268394945197, 318581332234)) (by decide) (by decide +kernel)

theorem throughHigh256 : highAcc rowCost 256 9856 (0,0) = (268394945197, 318581332234) :=
  @joinHigh rowCost 256 128 9728 (0,0) (266125790582, 307667920864) (268394945197, 318581332234) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (268394945197, 318581332234) = (277032431921, 330254024613) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=16) (n:=16)
    (state:=(268394945197, 318581332234)) (result:=(277032431921, 330254024613)) (by decide) (by decide +kernel)

theorem throughHigh128 : highAcc rowCost 128 9984 (0,0) = (277032431921, 330254024613) :=
  @joinHigh rowCost 128 128 9856 (0,0) (268394945197, 318581332234) (277032431921, 330254024613) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (277032431921, 330254024613) = (287254845808, 342880067672) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=16)
    (state:=(277032431921, 330254024613)) (result:=(287254845808, 342880067672)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 10112 (0,0) = (287254845808, 342880067672) :=
  @joinHigh rowCost 0 128 9984 (0,0) (277032431921, 330254024613) (287254845808, 342880067672) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow51
