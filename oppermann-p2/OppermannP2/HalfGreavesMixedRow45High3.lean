import OppermannP2.HalfGreavesMixedRow45High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow45

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (270381489079, 296740690764) = (272787459315, 307395695005) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=48) (n:=16)
    (state:=(270381489079, 296740690764)) (result:=(272787459315, 307395695005)) (by decide) (by decide +kernel)

theorem throughHigh384 : highAcc rowCost 384 9344 (0,0) = (272787459315, 307395695005) :=
  @joinHigh rowCost 384 128 9216 (0,0) (270381489079, 296740690764) (272787459315, 307395695005) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (272787459315, 307395695005) = (275244142111, 318585146909) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=32) (n:=16)
    (state:=(272787459315, 307395695005)) (result:=(275244142111, 318585146909)) (by decide) (by decide +kernel)

theorem throughHigh256 : highAcc rowCost 256 9472 (0,0) = (275244142111, 318585146909) :=
  @joinHigh rowCost 256 128 9344 (0,0) (272787459315, 307395695005) (275244142111, 318585146909) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (275244142111, 318585146909) = (277748095579, 330356640526) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=16) (n:=16)
    (state:=(275244142111, 318585146909)) (result:=(277748095579, 330356640526)) (by decide) (by decide +kernel)

theorem throughHigh128 : highAcc rowCost 128 9600 (0,0) = (277748095579, 330356640526) :=
  @joinHigh rowCost 128 128 9472 (0,0) (275244142111, 318585146909) (277748095579, 330356640526) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (277748095579, 330356640526) = (287424700643, 342996129540) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=16)
    (state:=(277748095579, 330356640526)) (result:=(287424700643, 342996129540)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9728 (0,0) = (287424700643, 342996129540) :=
  @joinHigh rowCost 0 128 9600 (0,0) (277748095579, 330356640526) (287424700643, 342996129540) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow45
