import OppermannP2.HalfGreavesMixedRow43High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (226181474566, 87466280259) = (227458906722, 91216405948) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=608) (n:=16)
    (state:=(226181474566, 87466280259)) (result:=(227458906722, 91216405948)) (by decide) (by decide +kernel)

theorem throughHigh4864 : highAcc rowCost 4864 4736 (0,0) = (227458906722, 91216405948) :=
  @joinHigh rowCost 4864 128 4608 (0,0) (226181474566, 87466280259) (227458906722, 91216405948) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (227458906722, 91216405948) = (228732039919, 95050968365) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=592) (n:=16)
    (state:=(227458906722, 91216405948)) (result:=(228732039919, 95050968365)) (by decide) (by decide +kernel)

theorem throughHigh4736 : highAcc rowCost 4736 4864 (0,0) = (228732039919, 95050968365) :=
  @joinHigh rowCost 4736 128 4736 (0,0) (227458906722, 91216405948) (228732039919, 95050968365) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (228732039919, 95050968365) = (229969653594, 98972401848) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=576) (n:=16)
    (state:=(228732039919, 95050968365)) (result:=(229969653594, 98972401848)) (by decide) (by decide +kernel)

theorem throughHigh4608 : highAcc rowCost 4608 4992 (0,0) = (229969653594, 98972401848) :=
  @joinHigh rowCost 4608 128 4864 (0,0) (228732039919, 95050968365) (229969653594, 98972401848) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (229969653594, 98972401848) = (231174432371, 102983355823) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=560) (n:=16)
    (state:=(229969653594, 98972401848)) (result:=(231174432371, 102983355823)) (by decide) (by decide +kernel)

theorem throughHigh4480 : highAcc rowCost 4480 5120 (0,0) = (231174432371, 102983355823) :=
  @joinHigh rowCost 4480 128 4992 (0,0) (229969653594, 98972401848) (231174432371, 102983355823) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (231174432371, 102983355823) = (232369693671, 107086510353) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=544) (n:=16)
    (state:=(231174432371, 102983355823)) (result:=(232369693671, 107086510353)) (by decide) (by decide +kernel)

theorem throughHigh4352 : highAcc rowCost 4352 5248 (0,0) = (232369693671, 107086510353) :=
  @joinHigh rowCost 4352 128 5120 (0,0) (231174432371, 102983355823) (232369693671, 107086510353) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (232369693671, 107086510353) = (233525636849, 111284659545) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=528) (n:=16)
    (state:=(232369693671, 107086510353)) (result:=(233525636849, 111284659545)) (by decide) (by decide +kernel)

theorem throughHigh4224 : highAcc rowCost 4224 5376 (0,0) = (233525636849, 111284659545) :=
  @joinHigh rowCost 4224 128 5248 (0,0) (232369693671, 107086510353) (233525636849, 111284659545) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (233525636849, 111284659545) = (234652455422, 115580873710) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=512) (n:=16)
    (state:=(233525636849, 111284659545)) (result:=(234652455422, 115580873710)) (by decide) (by decide +kernel)

theorem throughHigh4096 : highAcc rowCost 4096 5504 (0,0) = (234652455422, 115580873710) :=
  @joinHigh rowCost 4096 128 5376 (0,0) (233525636849, 111284659545) (234652455422, 115580873710) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (234652455422, 115580873710) = (235768755600, 119978268706) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=496) (n:=16)
    (state:=(234652455422, 115580873710)) (result:=(235768755600, 119978268706)) (by decide) (by decide +kernel)

theorem throughHigh3968 : highAcc rowCost 3968 5632 (0,0) = (235768755600, 119978268706) :=
  @joinHigh rowCost 3968 128 5504 (0,0) (234652455422, 115580873710) (235768755600, 119978268706) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (235768755600, 119978268706) = (236840106104, 124480185837) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=480) (n:=16)
    (state:=(235768755600, 119978268706)) (result:=(236840106104, 124480185837)) (by decide) (by decide +kernel)

theorem throughHigh3840 : highAcc rowCost 3840 5760 (0,0) = (236840106104, 124480185837) :=
  @joinHigh rowCost 3840 128 5632 (0,0) (235768755600, 119978268706) (236840106104, 124480185837) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (236840106104, 124480185837) = (237892290355, 129090244824) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=464) (n:=16)
    (state:=(236840106104, 124480185837)) (result:=(237892290355, 129090244824)) (by decide) (by decide +kernel)

theorem throughHigh3712 : highAcc rowCost 3712 5888 (0,0) = (237892290355, 129090244824) :=
  @joinHigh rowCost 3712 128 5760 (0,0) (236840106104, 124480185837) (237892290355, 129090244824) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (237892290355, 129090244824) = (238931934773, 133812159139) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=448) (n:=16)
    (state:=(237892290355, 129090244824)) (result:=(238931934773, 133812159139)) (by decide) (by decide +kernel)

theorem throughHigh3584 : highAcc rowCost 3584 6016 (0,0) = (238931934773, 133812159139) :=
  @joinHigh rowCost 3584 128 5888 (0,0) (237892290355, 129090244824) (238931934773, 133812159139) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (238931934773, 133812159139) = (239922734717, 138649954463) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=432) (n:=16)
    (state:=(238931934773, 133812159139)) (result:=(239922734717, 138649954463)) (by decide) (by decide +kernel)

theorem throughHigh3456 : highAcc rowCost 3456 6144 (0,0) = (239922734717, 138649954463) :=
  @joinHigh rowCost 3456 128 6016 (0,0) (238931934773, 133812159139) (239922734717, 138649954463) throughHigh3584 high3456

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
