import OppermannP2.HalfGreavesMixedRow39High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (235909710031, 96409974546) = (237242085506, 100598346167) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=544) (n:=16)
    (state:=(235909710031, 96409974546)) (result:=(237242085506, 100598346167)) (by decide) (by decide +kernel)

theorem throughHigh4352 : highAcc rowCost 4352 4736 (0,0) = (237242085506, 100598346167) :=
  @joinHigh rowCost 4352 128 4608 (0,0) (235909710031, 96409974546) (237242085506, 100598346167) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (237242085506, 100598346167) = (238569977120, 104886125272) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=528) (n:=16)
    (state:=(237242085506, 100598346167)) (result:=(238569977120, 104886125272)) (by decide) (by decide +kernel)

theorem throughHigh4224 : highAcc rowCost 4224 4864 (0,0) = (238569977120, 104886125272) :=
  @joinHigh rowCost 4224 128 4736 (0,0) (237242085506, 100598346167) (238569977120, 104886125272) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (238569977120, 104886125272) = (239860821490, 109276453453) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=512) (n:=16)
    (state:=(238569977120, 104886125272)) (result:=(239860821490, 109276453453)) (by decide) (by decide +kernel)

theorem throughHigh4096 : highAcc rowCost 4096 4992 (0,0) = (239860821490, 109276453453) :=
  @joinHigh rowCost 4096 128 4864 (0,0) (238569977120, 104886125272) (239860821490, 109276453453) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (239860821490, 109276453453) = (241117418710, 113772747209) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=496) (n:=16)
    (state:=(239860821490, 109276453453)) (result:=(241117418710, 113772747209)) (by decide) (by decide +kernel)

theorem throughHigh3968 : highAcc rowCost 3968 5120 (0,0) = (241117418710, 113772747209) :=
  @joinHigh rowCost 3968 128 4992 (0,0) (239860821490, 109276453453) (241117418710, 113772747209) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (241117418710, 113772747209) = (242364089098, 118378494816) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=480) (n:=16)
    (state:=(241117418710, 113772747209)) (result:=(242364089098, 118378494816)) (by decide) (by decide +kernel)

theorem throughHigh3840 : highAcc rowCost 3840 5248 (0,0) = (242364089098, 118378494816) :=
  @joinHigh rowCost 3840 128 5120 (0,0) (241117418710, 113772747209) (242364089098, 118378494816) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (242364089098, 118378494816) = (243569750261, 123097353046) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=464) (n:=16)
    (state:=(242364089098, 118378494816)) (result:=(243569750261, 123097353046)) (by decide) (by decide +kernel)

theorem throughHigh3712 : highAcc rowCost 3712 5376 (0,0) = (243569750261, 123097353046) :=
  @joinHigh rowCost 3712 128 5248 (0,0) (242364089098, 118378494816) (243569750261, 123097353046) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (243569750261, 123097353046) = (244745034150, 127933333735) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=448) (n:=16)
    (state:=(243569750261, 123097353046)) (result:=(244745034150, 127933333735)) (by decide) (by decide +kernel)

theorem throughHigh3584 : highAcc rowCost 3584 5504 (0,0) = (244745034150, 127933333735) :=
  @joinHigh rowCost 3584 128 5376 (0,0) (243569750261, 123097353046) (244745034150, 127933333735) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (244745034150, 127933333735) = (245909347238, 132890549174) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=432) (n:=16)
    (state:=(244745034150, 127933333735)) (result:=(245909347238, 132890549174)) (by decide) (by decide +kernel)

theorem throughHigh3456 : highAcc rowCost 3456 5632 (0,0) = (245909347238, 132890549174) :=
  @joinHigh rowCost 3456 128 5504 (0,0) (244745034150, 127933333735) (245909347238, 132890549174) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (245909347238, 132890549174) = (247026777334, 137973419471) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=416) (n:=16)
    (state:=(245909347238, 132890549174)) (result:=(247026777334, 137973419471)) (by decide) (by decide +kernel)

theorem throughHigh3328 : highAcc rowCost 3328 5760 (0,0) = (247026777334, 137973419471) :=
  @joinHigh rowCost 3328 128 5632 (0,0) (245909347238, 132890549174) (247026777334, 137973419471) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (247026777334, 137973419471) = (248124216822, 143186738719) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=400) (n:=16)
    (state:=(247026777334, 137973419471)) (result:=(248124216822, 143186738719)) (by decide) (by decide +kernel)

theorem throughHigh3200 : highAcc rowCost 3200 5888 (0,0) = (248124216822, 143186738719) :=
  @joinHigh rowCost 3200 128 5760 (0,0) (247026777334, 137973419471) (248124216822, 143186738719) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (248124216822, 143186738719) = (249208577129, 148535472936) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=384) (n:=16)
    (state:=(248124216822, 143186738719)) (result:=(249208577129, 148535472936)) (by decide) (by decide +kernel)

theorem throughHigh3072 : highAcc rowCost 3072 6016 (0,0) = (249208577129, 148535472936) :=
  @joinHigh rowCost 3072 128 5888 (0,0) (248124216822, 143186738719) (249208577129, 148535472936) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (249208577129, 148535472936) = (250241992124, 154025014435) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=368) (n:=16)
    (state:=(249208577129, 148535472936)) (result:=(250241992124, 154025014435)) (by decide) (by decide +kernel)

theorem throughHigh2944 : highAcc rowCost 2944 6144 (0,0) = (250241992124, 154025014435) :=
  @joinHigh rowCost 2944 128 6016 (0,0) (249208577129, 148535472936) (250241992124, 154025014435) throughHigh3072 high2944

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
