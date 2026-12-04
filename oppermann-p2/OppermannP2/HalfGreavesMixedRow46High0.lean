import OppermannP2.HalfGreavesMixedRow46Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow46

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9664 : highAcc rowCost 9664 128 (0, 0) = (64878017338, 443674663) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1208) (n:=16)
    (state:=(0, 0)) (result:=(64878017338, 443674663)) (by decide) (by decide +kernel)

theorem throughHigh9664 : highAcc rowCost 9664 128 (0,0) = (64878017338, 443674663) :=
  high9664

set_option maxHeartbeats 0 in
private theorem high9536 : highAcc rowCost 9536 128 (64878017338, 443674663) = (83101018393, 1196704440) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1192) (n:=16)
    (state:=(64878017338, 443674663)) (result:=(83101018393, 1196704440)) (by decide) (by decide +kernel)

theorem throughHigh9536 : highAcc rowCost 9536 256 (0,0) = (83101018393, 1196704440) :=
  @joinHigh rowCost 9536 128 128 (0,0) (64878017338, 443674663) (83101018393, 1196704440) throughHigh9664 high9536

set_option maxHeartbeats 0 in
private theorem high9408 : highAcc rowCost 9408 128 (83101018393, 1196704440) = (98138209478, 2135583950) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1176) (n:=16)
    (state:=(83101018393, 1196704440)) (result:=(98138209478, 2135583950)) (by decide) (by decide +kernel)

theorem throughHigh9408 : highAcc rowCost 9408 384 (0,0) = (98138209478, 2135583950) :=
  @joinHigh rowCost 9408 128 256 (0,0) (83101018393, 1196704440) (98138209478, 2135583950) throughHigh9536 high9408

set_option maxHeartbeats 0 in
private theorem high9280 : highAcc rowCost 9280 128 (98138209478, 2135583950) = (118809315854, 3294100980) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1160) (n:=16)
    (state:=(98138209478, 2135583950)) (result:=(118809315854, 3294100980)) (by decide) (by decide +kernel)

theorem throughHigh9280 : highAcc rowCost 9280 512 (0,0) = (118809315854, 3294100980) :=
  @joinHigh rowCost 9280 128 384 (0,0) (98138209478, 2135583950) (118809315854, 3294100980) throughHigh9408 high9280

set_option maxHeartbeats 0 in
private theorem high9152 : highAcc rowCost 9152 128 (118809315854, 3294100980) = (126313693687, 4584327887) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1144) (n:=16)
    (state:=(118809315854, 3294100980)) (result:=(126313693687, 4584327887)) (by decide) (by decide +kernel)

theorem throughHigh9152 : highAcc rowCost 9152 640 (0,0) = (126313693687, 4584327887) :=
  @joinHigh rowCost 9152 128 512 (0,0) (118809315854, 3294100980) (126313693687, 4584327887) throughHigh9280 high9152

set_option maxHeartbeats 0 in
private theorem high9024 : highAcc rowCost 9024 128 (126313693687, 4584327887) = (134530505710, 6002994006) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1128) (n:=16)
    (state:=(126313693687, 4584327887)) (result:=(134530505710, 6002994006)) (by decide) (by decide +kernel)

theorem throughHigh9024 : highAcc rowCost 9024 768 (0,0) = (134530505710, 6002994006) :=
  @joinHigh rowCost 9024 128 640 (0,0) (126313693687, 4584327887) (134530505710, 6002994006) throughHigh9152 high9024

set_option maxHeartbeats 0 in
private theorem high8896 : highAcc rowCost 8896 128 (134530505710, 6002994006) = (143871381778, 7520703781) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1112) (n:=16)
    (state:=(134530505710, 6002994006)) (result:=(143871381778, 7520703781)) (by decide) (by decide +kernel)

theorem throughHigh8896 : highAcc rowCost 8896 896 (0,0) = (143871381778, 7520703781) :=
  @joinHigh rowCost 8896 128 768 (0,0) (134530505710, 6002994006) (143871381778, 7520703781) throughHigh9024 high8896

set_option maxHeartbeats 0 in
private theorem high8768 : highAcc rowCost 8768 128 (143871381778, 7520703781) = (149100599881, 9132933770) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1096) (n:=16)
    (state:=(143871381778, 7520703781)) (result:=(149100599881, 9132933770)) (by decide) (by decide +kernel)

theorem throughHigh8768 : highAcc rowCost 8768 1024 (0,0) = (149100599881, 9132933770) :=
  @joinHigh rowCost 8768 128 896 (0,0) (143871381778, 7520703781) (149100599881, 9132933770) throughHigh8896 high8768

set_option maxHeartbeats 0 in
private theorem high8640 : highAcc rowCost 8640 128 (149100599881, 9132933770) = (154541812809, 10826130389) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1080) (n:=16)
    (state:=(149100599881, 9132933770)) (result:=(154541812809, 10826130389)) (by decide) (by decide +kernel)

theorem throughHigh8640 : highAcc rowCost 8640 1152 (0,0) = (154541812809, 10826130389) :=
  @joinHigh rowCost 8640 128 1024 (0,0) (149100599881, 9132933770) (154541812809, 10826130389) throughHigh8768 high8640

set_option maxHeartbeats 0 in
private theorem high8512 : highAcc rowCost 8512 128 (154541812809, 10826130389) = (159701598426, 12589601138) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1064) (n:=16)
    (state:=(154541812809, 10826130389)) (result:=(159701598426, 12589601138)) (by decide) (by decide +kernel)

theorem throughHigh8512 : highAcc rowCost 8512 1280 (0,0) = (159701598426, 12589601138) :=
  @joinHigh rowCost 8512 128 1152 (0,0) (154541812809, 10826130389) (159701598426, 12589601138) throughHigh8640 high8512

set_option maxHeartbeats 0 in
private theorem high8384 : highAcc rowCost 8384 128 (159701598426, 12589601138) = (165391571153, 14439770091) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1048) (n:=16)
    (state:=(159701598426, 12589601138)) (result:=(165391571153, 14439770091)) (by decide) (by decide +kernel)

theorem throughHigh8384 : highAcc rowCost 8384 1408 (0,0) = (165391571153, 14439770091) :=
  @joinHigh rowCost 8384 128 1280 (0,0) (159701598426, 12589601138) (165391571153, 14439770091) throughHigh8512 high8384

set_option maxHeartbeats 0 in
private theorem high8256 : highAcc rowCost 8256 128 (165391571153, 14439770091) = (170228091528, 16371212752) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1032) (n:=16)
    (state:=(165391571153, 14439770091)) (result:=(170228091528, 16371212752)) (by decide) (by decide +kernel)

theorem throughHigh8256 : highAcc rowCost 8256 1536 (0,0) = (170228091528, 16371212752) :=
  @joinHigh rowCost 8256 128 1408 (0,0) (165391571153, 14439770091) (170228091528, 16371212752) throughHigh8384 high8256

set_option maxHeartbeats 0 in
private theorem high8128 : highAcc rowCost 8128 128 (170228091528, 16371212752) = (174769034068, 18378713842) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1016) (n:=16)
    (state:=(170228091528, 16371212752)) (result:=(174769034068, 18378713842)) (by decide) (by decide +kernel)

theorem throughHigh8128 : highAcc rowCost 8128 1664 (0,0) = (174769034068, 18378713842) :=
  @joinHigh rowCost 8128 128 1536 (0,0) (170228091528, 16371212752) (174769034068, 18378713842) throughHigh8256 high8128

set_option maxHeartbeats 0 in
private theorem high8000 : highAcc rowCost 8000 128 (174769034068, 18378713842) = (178661508702, 20459967348) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1000) (n:=16)
    (state:=(174769034068, 18378713842)) (result:=(178661508702, 20459967348)) (by decide) (by decide +kernel)

theorem throughHigh8000 : highAcc rowCost 8000 1792 (0,0) = (178661508702, 20459967348) :=
  @joinHigh rowCost 8000 128 1664 (0,0) (174769034068, 18378713842) (178661508702, 20459967348) throughHigh8128 high8000

set_option maxHeartbeats 0 in
private theorem high7872 : highAcc rowCost 7872 128 (178661508702, 20459967348) = (182341768331, 22610622173) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=984) (n:=16)
    (state:=(178661508702, 20459967348)) (result:=(182341768331, 22610622173)) (by decide) (by decide +kernel)

theorem throughHigh7872 : highAcc rowCost 7872 1920 (0,0) = (182341768331, 22610622173) :=
  @joinHigh rowCost 7872 128 1792 (0,0) (178661508702, 20459967348) (182341768331, 22610622173) throughHigh8000 high7872

set_option maxHeartbeats 0 in
private theorem high7744 : highAcc rowCost 7744 128 (182341768331, 22610622173) = (185508329770, 24828070485) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=968) (n:=16)
    (state:=(182341768331, 22610622173)) (result:=(185508329770, 24828070485)) (by decide) (by decide +kernel)

theorem throughHigh7744 : highAcc rowCost 7744 2048 (0,0) = (185508329770, 24828070485) :=
  @joinHigh rowCost 7744 128 1920 (0,0) (182341768331, 22610622173) (185508329770, 24828070485) throughHigh7872 high7744

set_option maxHeartbeats 0 in
private theorem high7616 : highAcc rowCost 7616 128 (185508329770, 24828070485) = (188458763953, 27109932815) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=952) (n:=16)
    (state:=(185508329770, 24828070485)) (result:=(188458763953, 27109932815)) (by decide) (by decide +kernel)

theorem throughHigh7616 : highAcc rowCost 7616 2176 (0,0) = (188458763953, 27109932815) :=
  @joinHigh rowCost 7616 128 2048 (0,0) (185508329770, 24828070485) (188458763953, 27109932815) throughHigh7744 high7616

set_option maxHeartbeats 0 in
private theorem high7488 : highAcc rowCost 7488 128 (188458763953, 27109932815) = (191138763750, 29454451703) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=936) (n:=16)
    (state:=(188458763953, 27109932815)) (result:=(191138763750, 29454451703)) (by decide) (by decide +kernel)

theorem throughHigh7488 : highAcc rowCost 7488 2304 (0,0) = (191138763750, 29454451703) :=
  @joinHigh rowCost 7488 128 2176 (0,0) (188458763953, 27109932815) (191138763750, 29454451703) throughHigh7616 high7488

set_option maxHeartbeats 0 in
private theorem high7360 : highAcc rowCost 7360 128 (191138763750, 29454451703) = (193582618624, 31860406365) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=920) (n:=16)
    (state:=(191138763750, 29454451703)) (result:=(193582618624, 31860406365)) (by decide) (by decide +kernel)

theorem throughHigh7360 : highAcc rowCost 7360 2432 (0,0) = (193582618624, 31860406365) :=
  @joinHigh rowCost 7360 128 2304 (0,0) (191138763750, 29454451703) (193582618624, 31860406365) throughHigh7488 high7360

set_option maxHeartbeats 0 in
private theorem high7232 : highAcc rowCost 7232 128 (193582618624, 31860406365) = (195814910568, 34326170532) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=904) (n:=16)
    (state:=(193582618624, 31860406365)) (result:=(195814910568, 34326170532)) (by decide) (by decide +kernel)

theorem throughHigh7232 : highAcc rowCost 7232 2560 (0,0) = (195814910568, 34326170532) :=
  @joinHigh rowCost 7232 128 2432 (0,0) (193582618624, 31860406365) (195814910568, 34326170532) throughHigh7360 high7232

set_option maxHeartbeats 0 in
private theorem high7104 : highAcc rowCost 7104 128 (195814910568, 34326170532) = (197878169962, 36851036104) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=888) (n:=16)
    (state:=(195814910568, 34326170532)) (result:=(197878169962, 36851036104)) (by decide) (by decide +kernel)

theorem throughHigh7104 : highAcc rowCost 7104 2688 (0,0) = (197878169962, 36851036104) :=
  @joinHigh rowCost 7104 128 2560 (0,0) (195814910568, 34326170532) (197878169962, 36851036104) throughHigh7232 high7104

set_option maxHeartbeats 0 in
private theorem high6976 : highAcc rowCost 6976 128 (197878169962, 36851036104) = (199799495367, 39434398467) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=872) (n:=16)
    (state:=(197878169962, 36851036104)) (result:=(199799495367, 39434398467)) (by decide) (by decide +kernel)

theorem throughHigh6976 : highAcc rowCost 6976 2816 (0,0) = (199799495367, 39434398467) :=
  @joinHigh rowCost 6976 128 2688 (0,0) (197878169962, 36851036104) (199799495367, 39434398467) throughHigh7104 high6976

set_option maxHeartbeats 0 in
private theorem high6848 : highAcc rowCost 6848 128 (199799495367, 39434398467) = (201604391279, 42076284325) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=856) (n:=16)
    (state:=(199799495367, 39434398467)) (result:=(201604391279, 42076284325)) (by decide) (by decide +kernel)

theorem throughHigh6848 : highAcc rowCost 6848 2944 (0,0) = (201604391279, 42076284325) :=
  @joinHigh rowCost 6848 128 2816 (0,0) (199799495367, 39434398467) (201604391279, 42076284325) throughHigh6976 high6848

set_option maxHeartbeats 0 in
private theorem high6720 : highAcc rowCost 6720 128 (201604391279, 42076284325) = (203330207405, 44776850518) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=840) (n:=16)
    (state:=(201604391279, 42076284325)) (result:=(203330207405, 44776850518)) (by decide) (by decide +kernel)

theorem throughHigh6720 : highAcc rowCost 6720 3072 (0,0) = (203330207405, 44776850518) :=
  @joinHigh rowCost 6720 128 2944 (0,0) (201604391279, 42076284325) (203330207405, 44776850518) throughHigh6848 high6720

end OppermannP2.HalfGreaves.MixedFamily.MixedRow46
