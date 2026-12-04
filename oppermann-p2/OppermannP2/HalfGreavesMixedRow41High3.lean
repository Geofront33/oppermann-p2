import OppermannP2.HalfGreavesMixedRow41High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (230943189820, 91772783313) = (232247515285, 95732783640) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=576) (n:=16)
    (state:=(230943189820, 91772783313)) (result:=(232247515285, 95732783640)) (by decide) (by decide +kernel)

theorem throughHigh4608 : highAcc rowCost 4608 4736 (0,0) = (232247515285, 95732783640) :=
  @joinHigh rowCost 4608 128 4608 (0,0) (230943189820, 91772783313) (232247515285, 95732783640) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (232247515285, 95732783640) = (233547451286, 99784274780) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=560) (n:=16)
    (state:=(232247515285, 95732783640)) (result:=(233547451286, 99784274780)) (by decide) (by decide +kernel)

theorem throughHigh4480 : highAcc rowCost 4480 4864 (0,0) = (233547451286, 99784274780) :=
  @joinHigh rowCost 4480 128 4736 (0,0) (232247515285, 95732783640) (233547451286, 99784274780) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (233547451286, 99784274780) = (234811119985, 103930017121) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=544) (n:=16)
    (state:=(233547451286, 99784274780)) (result:=(234811119985, 103930017121)) (by decide) (by decide +kernel)

theorem throughHigh4352 : highAcc rowCost 4352 4992 (0,0) = (234811119985, 103930017121) :=
  @joinHigh rowCost 4352 128 4864 (0,0) (233547451286, 99784274780) (234811119985, 103930017121) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (234811119985, 103930017121) = (236041262526, 108173013435) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=528) (n:=16)
    (state:=(234811119985, 103930017121)) (result:=(236041262526, 108173013435)) (by decide) (by decide +kernel)

theorem throughHigh4224 : highAcc rowCost 4224 5120 (0,0) = (236041262526, 108173013435) :=
  @joinHigh rowCost 4224 128 4992 (0,0) (234811119985, 103930017121) (236041262526, 108173013435) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (236041262526, 108173013435) = (237261687222, 112516315333) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=512) (n:=16)
    (state:=(236041262526, 108173013435)) (result:=(237261687222, 112516315333)) (by decide) (by decide +kernel)

theorem throughHigh4096 : highAcc rowCost 4096 5248 (0,0) = (237261687222, 112516315333) :=
  @joinHigh rowCost 4096 128 5120 (0,0) (236041262526, 108173013435) (237261687222, 112516315333) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (237261687222, 112516315333) = (238441966045, 116963112874) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=496) (n:=16)
    (state:=(237261687222, 112516315333)) (result:=(238441966045, 116963112874)) (by decide) (by decide +kernel)

theorem throughHigh3968 : highAcc rowCost 3968 5376 (0,0) = (238441966045, 116963112874) :=
  @joinHigh rowCost 3968 128 5248 (0,0) (237261687222, 112516315333) (238441966045, 116963112874) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (238441966045, 116963112874) = (239592507115, 121516908171) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=480) (n:=16)
    (state:=(238441966045, 116963112874)) (result:=(239592507115, 121516908171)) (by decide) (by decide +kernel)

theorem throughHigh3840 : highAcc rowCost 3840 5504 (0,0) = (239592507115, 121516908171) :=
  @joinHigh rowCost 3840 128 5376 (0,0) (238441966045, 116963112874) (239592507115, 121516908171) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (239592507115, 121516908171) = (240732308349, 126181273052) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=464) (n:=16)
    (state:=(239592507115, 121516908171)) (result:=(240732308349, 126181273052)) (by decide) (by decide +kernel)

theorem throughHigh3712 : highAcc rowCost 3712 5632 (0,0) = (240732308349, 126181273052) :=
  @joinHigh rowCost 3712 128 5504 (0,0) (239592507115, 121516908171) (240732308349, 126181273052) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (240732308349, 126181273052) = (241826213601, 130960041821) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=448) (n:=16)
    (state:=(240732308349, 126181273052)) (result:=(241826213601, 130960041821)) (by decide) (by decide +kernel)

theorem throughHigh3584 : highAcc rowCost 3584 5760 (0,0) = (241826213601, 130960041821) :=
  @joinHigh rowCost 3584 128 5632 (0,0) (240732308349, 126181273052) (241826213601, 130960041821) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (241826213601, 130960041821) = (242900549099, 135857370184) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=432) (n:=16)
    (state:=(241826213601, 130960041821)) (result:=(242900549099, 135857370184)) (by decide) (by decide +kernel)

theorem throughHigh3456 : highAcc rowCost 3456 5888 (0,0) = (242900549099, 135857370184) :=
  @joinHigh rowCost 3456 128 5760 (0,0) (241826213601, 130960041821) (242900549099, 135857370184) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (242900549099, 135857370184) = (243962080768, 140877541980) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=416) (n:=16)
    (state:=(242900549099, 135857370184)) (result:=(243962080768, 140877541980)) (by decide) (by decide +kernel)

theorem throughHigh3328 : highAcc rowCost 3328 6016 (0,0) = (243962080768, 140877541980) :=
  @joinHigh rowCost 3328 128 5888 (0,0) (242900549099, 135857370184) (243962080768, 140877541980) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (243962080768, 140877541980) = (244973739658, 146025204316) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=400) (n:=16)
    (state:=(243962080768, 140877541980)) (result:=(244973739658, 146025204316)) (by decide) (by decide +kernel)

theorem throughHigh3200 : highAcc rowCost 3200 6144 (0,0) = (244973739658, 146025204316) :=
  @joinHigh rowCost 3200 128 6016 (0,0) (243962080768, 140877541980) (244973739658, 146025204316) throughHigh3328 high3200

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
