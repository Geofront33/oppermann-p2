import OppermannP2.HalfGreavesMixedRow40High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (216685746841, 51627608386) = (218296439239, 54758066707) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=752) (n:=16)
    (state:=(216685746841, 51627608386)) (result:=(218296439239, 54758066707)) (by decide) (by decide +kernel)

theorem throughHigh6016 : highAcc rowCost 6016 3200 (0,0) = (218296439239, 54758066707) :=
  @joinHigh rowCost 6016 128 3072 (0,0) (216685746841, 51627608386) (218296439239, 54758066707) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (218296439239, 54758066707) = (219833525174, 57957142979) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=736) (n:=16)
    (state:=(218296439239, 54758066707)) (result:=(219833525174, 57957142979)) (by decide) (by decide +kernel)

theorem throughHigh5888 : highAcc rowCost 5888 3328 (0,0) = (219833525174, 57957142979) :=
  @joinHigh rowCost 5888 128 3200 (0,0) (218296439239, 54758066707) (219833525174, 57957142979) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (219833525174, 57957142979) = (221302375374, 61225913864) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=720) (n:=16)
    (state:=(219833525174, 57957142979)) (result:=(221302375374, 61225913864)) (by decide) (by decide +kernel)

theorem throughHigh5760 : highAcc rowCost 5760 3456 (0,0) = (221302375374, 61225913864) :=
  @joinHigh rowCost 5760 128 3328 (0,0) (219833525174, 57957142979) (221302375374, 61225913864) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (221302375374, 61225913864) = (222705186449, 64565332645) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=704) (n:=16)
    (state:=(221302375374, 61225913864)) (result:=(222705186449, 64565332645)) (by decide) (by decide +kernel)

theorem throughHigh5632 : highAcc rowCost 5632 3584 (0,0) = (222705186449, 64565332645) :=
  @joinHigh rowCost 5632 128 3456 (0,0) (221302375374, 61225913864) (222705186449, 64565332645) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (222705186449, 64565332645) = (224043308297, 67976652977) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=688) (n:=16)
    (state:=(222705186449, 64565332645)) (result:=(224043308297, 67976652977)) (by decide) (by decide +kernel)

theorem throughHigh5504 : highAcc rowCost 5504 3712 (0,0) = (224043308297, 67976652977) :=
  @joinHigh rowCost 5504 128 3584 (0,0) (222705186449, 64565332645) (224043308297, 67976652977) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (224043308297, 67976652977) = (225322756623, 71461111361) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=672) (n:=16)
    (state:=(224043308297, 67976652977)) (result:=(225322756623, 71461111361)) (by decide) (by decide +kernel)

theorem throughHigh5376 : highAcc rowCost 5376 3840 (0,0) = (225322756623, 71461111361) :=
  @joinHigh rowCost 5376 128 3712 (0,0) (224043308297, 67976652977) (225322756623, 71461111361) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (225322756623, 71461111361) = (226598325548, 75020352549) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=656) (n:=16)
    (state:=(225322756623, 71461111361)) (result:=(226598325548, 75020352549)) (by decide) (by decide +kernel)

theorem throughHigh5248 : highAcc rowCost 5248 3968 (0,0) = (226598325548, 75020352549) :=
  @joinHigh rowCost 5248 128 3840 (0,0) (225322756623, 71461111361) (226598325548, 75020352549) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (226598325548, 75020352549) = (227967822155, 78657725771) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=640) (n:=16)
    (state:=(226598325548, 75020352549)) (result:=(227967822155, 78657725771)) (by decide) (by decide +kernel)

theorem throughHigh5120 : highAcc rowCost 5120 4096 (0,0) = (227967822155, 78657725771) :=
  @joinHigh rowCost 5120 128 3968 (0,0) (226598325548, 75020352549) (227967822155, 78657725771) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (227967822155, 78657725771) = (229313112335, 82376306711) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=624) (n:=16)
    (state:=(227967822155, 78657725771)) (result:=(229313112335, 82376306711)) (by decide) (by decide +kernel)

theorem throughHigh4992 : highAcc rowCost 4992 4224 (0,0) = (229313112335, 82376306711) :=
  @joinHigh rowCost 4992 128 4096 (0,0) (227967822155, 78657725771) (229313112335, 82376306711) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (229313112335, 82376306711) = (230679840673, 86179052243) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=608) (n:=16)
    (state:=(229313112335, 82376306711)) (result:=(230679840673, 86179052243)) (by decide) (by decide +kernel)

theorem throughHigh4864 : highAcc rowCost 4864 4352 (0,0) = (230679840673, 86179052243) :=
  @joinHigh rowCost 4864 128 4224 (0,0) (229313112335, 82376306711) (230679840673, 86179052243) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (230679840673, 86179052243) = (232056832703, 90068696748) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=592) (n:=16)
    (state:=(230679840673, 86179052243)) (result:=(232056832703, 90068696748)) (by decide) (by decide +kernel)

theorem throughHigh4736 : highAcc rowCost 4736 4480 (0,0) = (232056832703, 90068696748) :=
  @joinHigh rowCost 4736 128 4352 (0,0) (230679840673, 86179052243) (232056832703, 90068696748) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (232056832703, 90068696748) = (233400032264, 94047942959) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=576) (n:=16)
    (state:=(232056832703, 90068696748)) (result:=(233400032264, 94047942959)) (by decide) (by decide +kernel)

theorem throughHigh4608 : highAcc rowCost 4608 4608 (0,0) = (233400032264, 94047942959) :=
  @joinHigh rowCost 4608 128 4480 (0,0) (232056832703, 90068696748) (233400032264, 94047942959) throughHigh4736 high4608

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
