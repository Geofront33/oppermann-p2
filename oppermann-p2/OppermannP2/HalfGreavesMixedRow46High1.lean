import OppermannP2.HalfGreavesMixedRow46High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow46

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6592 : highAcc rowCost 6592 128 (203330207405, 44776850518) = (204966466530, 47536603074) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=824) (n:=16)
    (state:=(203330207405, 44776850518)) (result:=(204966466530, 47536603074)) (by decide) (by decide +kernel)

theorem throughHigh6592 : highAcc rowCost 6592 3200 (0,0) = (204966466530, 47536603074) :=
  @joinHigh rowCost 6592 128 3072 (0,0) (203330207405, 44776850518) (204966466530, 47536603074) throughHigh6720 high6592

set_option maxHeartbeats 0 in
private theorem high6464 : highAcc rowCost 6464 128 (204966466530, 47536603074) = (206533057905, 50356054248) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=808) (n:=16)
    (state:=(204966466530, 47536603074)) (result:=(206533057905, 50356054248)) (by decide) (by decide +kernel)

theorem throughHigh6464 : highAcc rowCost 6464 3328 (0,0) = (206533057905, 50356054248) :=
  @joinHigh rowCost 6464 128 3200 (0,0) (204966466530, 47536603074) (206533057905, 50356054248) throughHigh6592 high6464

set_option maxHeartbeats 0 in
private theorem high6336 : highAcc rowCost 6336 128 (206533057905, 50356054248) = (208016478876, 53235805791) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=792) (n:=16)
    (state:=(206533057905, 50356054248)) (result:=(208016478876, 53235805791)) (by decide) (by decide +kernel)

theorem throughHigh6336 : highAcc rowCost 6336 3456 (0,0) = (208016478876, 53235805791) :=
  @joinHigh rowCost 6336 128 3328 (0,0) (206533057905, 50356054248) (208016478876, 53235805791) throughHigh6464 high6336

set_option maxHeartbeats 0 in
private theorem high6208 : highAcc rowCost 6208 128 (208016478876, 53235805791) = (209436965758, 56176560126) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=776) (n:=16)
    (state:=(208016478876, 53235805791)) (result:=(209436965758, 56176560126)) (by decide) (by decide +kernel)

theorem throughHigh6208 : highAcc rowCost 6208 3584 (0,0) = (209436965758, 56176560126) :=
  @joinHigh rowCost 6208 128 3456 (0,0) (208016478876, 53235805791) (209436965758, 56176560126) throughHigh6336 high6208

set_option maxHeartbeats 0 in
private theorem high6080 : highAcc rowCost 6080 128 (209436965758, 56176560126) = (210790430284, 59179109528) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=760) (n:=16)
    (state:=(209436965758, 56176560126)) (result:=(210790430284, 59179109528)) (by decide) (by decide +kernel)

theorem throughHigh6080 : highAcc rowCost 6080 3712 (0,0) = (210790430284, 59179109528) :=
  @joinHigh rowCost 6080 128 3584 (0,0) (209436965758, 56176560126) (210790430284, 59179109528) throughHigh6208 high6080

set_option maxHeartbeats 0 in
private theorem high5952 : highAcc rowCost 5952 128 (210790430284, 59179109528) = (212080379589, 62244320096) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=744) (n:=16)
    (state:=(210790430284, 59179109528)) (result:=(212080379589, 62244320096)) (by decide) (by decide +kernel)

theorem throughHigh5952 : highAcc rowCost 5952 3840 (0,0) = (212080379589, 62244320096) :=
  @joinHigh rowCost 5952 128 3712 (0,0) (210790430284, 59179109528) (212080379589, 62244320096) throughHigh6080 high5952

set_option maxHeartbeats 0 in
private theorem high5824 : highAcc rowCost 5824 128 (212080379589, 62244320096) = (213452658570, 65374091404) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=728) (n:=16)
    (state:=(212080379589, 62244320096)) (result:=(213452658570, 65374091404)) (by decide) (by decide +kernel)

theorem throughHigh5824 : highAcc rowCost 5824 3968 (0,0) = (213452658570, 65374091404) :=
  @joinHigh rowCost 5824 128 3840 (0,0) (212080379589, 62244320096) (213452658570, 65374091404) throughHigh5952 high5824

set_option maxHeartbeats 0 in
private theorem high5696 : highAcc rowCost 5696 128 (213452658570, 65374091404) = (214838053830, 68571079730) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=712) (n:=16)
    (state:=(213452658570, 65374091404)) (result:=(214838053830, 68571079730)) (by decide) (by decide +kernel)

theorem throughHigh5696 : highAcc rowCost 5696 4096 (0,0) = (214838053830, 68571079730) :=
  @joinHigh rowCost 5696 128 3968 (0,0) (213452658570, 65374091404) (214838053830, 68571079730) throughHigh5824 high5696

set_option maxHeartbeats 0 in
private theorem high5568 : highAcc rowCost 5568 128 (214838053830, 68571079730) = (216219439880, 71837600182) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=696) (n:=16)
    (state:=(214838053830, 68571079730)) (result:=(216219439880, 71837600182)) (by decide) (by decide +kernel)

theorem throughHigh5568 : highAcc rowCost 5568 4224 (0,0) = (216219439880, 71837600182) :=
  @joinHigh rowCost 5568 128 4096 (0,0) (214838053830, 68571079730) (216219439880, 71837600182) throughHigh5696 high5568

set_option maxHeartbeats 0 in
private theorem high5440 : highAcc rowCost 5440 128 (216219439880, 71837600182) = (217609987307, 75175792106) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=680) (n:=16)
    (state:=(216219439880, 71837600182)) (result:=(217609987307, 75175792106)) (by decide) (by decide +kernel)

theorem throughHigh5440 : highAcc rowCost 5440 4352 (0,0) = (217609987307, 75175792106) :=
  @joinHigh rowCost 5440 128 4224 (0,0) (216219439880, 71837600182) (217609987307, 75175792106) throughHigh5568 high5440

set_option maxHeartbeats 0 in
private theorem high5312 : highAcc rowCost 5312 128 (217609987307, 75175792106) = (218998809166, 78587664568) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=664) (n:=16)
    (state:=(217609987307, 75175792106)) (result:=(218998809166, 78587664568)) (by decide) (by decide +kernel)

theorem throughHigh5312 : highAcc rowCost 5312 4480 (0,0) = (218998809166, 78587664568) :=
  @joinHigh rowCost 5312 128 4352 (0,0) (217609987307, 75175792106) (218998809166, 78587664568) throughHigh5440 high5312

set_option maxHeartbeats 0 in
private theorem high5184 : highAcc rowCost 5184 128 (218998809166, 78587664568) = (220331631039, 82075275942) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=648) (n:=16)
    (state:=(218998809166, 78587664568)) (result:=(220331631039, 82075275942)) (by decide) (by decide +kernel)

theorem throughHigh5184 : highAcc rowCost 5184 4608 (0,0) = (220331631039, 82075275942) :=
  @joinHigh rowCost 5184 128 4480 (0,0) (218998809166, 78587664568) (220331631039, 82075275942) throughHigh5312 high5184

set_option maxHeartbeats 0 in
private theorem high5056 : highAcc rowCost 5056 128 (220331631039, 82075275942) = (221656982548, 85640741329) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=632) (n:=16)
    (state:=(220331631039, 82075275942)) (result:=(221656982548, 85640741329)) (by decide) (by decide +kernel)

theorem throughHigh5056 : highAcc rowCost 5056 4736 (0,0) = (221656982548, 85640741329) :=
  @joinHigh rowCost 5056 128 4608 (0,0) (220331631039, 82075275942) (221656982548, 85640741329) throughHigh5184 high5056

set_option maxHeartbeats 0 in
private theorem high4928 : highAcc rowCost 4928 128 (221656982548, 85640741329) = (222971647514, 89286147613) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=616) (n:=16)
    (state:=(221656982548, 85640741329)) (result:=(222971647514, 89286147613)) (by decide) (by decide +kernel)

theorem throughHigh4928 : highAcc rowCost 4928 4864 (0,0) = (222971647514, 89286147613) :=
  @joinHigh rowCost 4928 128 4736 (0,0) (221656982548, 85640741329) (222971647514, 89286147613) throughHigh5056 high4928

set_option maxHeartbeats 0 in
private theorem high4800 : highAcc rowCost 4800 128 (222971647514, 89286147613) = (224230955770, 93013694393) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=600) (n:=16)
    (state:=(222971647514, 89286147613)) (result:=(224230955770, 93013694393)) (by decide) (by decide +kernel)

theorem throughHigh4800 : highAcc rowCost 4800 4992 (0,0) = (224230955770, 93013694393) :=
  @joinHigh rowCost 4800 128 4864 (0,0) (222971647514, 89286147613) (224230955770, 93013694393) throughHigh4928 high4800

set_option maxHeartbeats 0 in
private theorem high4672 : highAcc rowCost 4672 128 (224230955770, 93013694393) = (225472698952, 96825748474) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=584) (n:=16)
    (state:=(224230955770, 93013694393)) (result:=(225472698952, 96825748474)) (by decide) (by decide +kernel)

theorem throughHigh4672 : highAcc rowCost 4672 5120 (0,0) = (225472698952, 96825748474) :=
  @joinHigh rowCost 4672 128 4992 (0,0) (224230955770, 93013694393) (225472698952, 96825748474) throughHigh4800 high4672

set_option maxHeartbeats 0 in
private theorem high4544 : highAcc rowCost 4544 128 (225472698952, 96825748474) = (226700745015, 100724668899) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=568) (n:=16)
    (state:=(225472698952, 96825748474)) (result:=(226700745015, 100724668899)) (by decide) (by decide +kernel)

theorem throughHigh4544 : highAcc rowCost 4544 5248 (0,0) = (226700745015, 100724668899) :=
  @joinHigh rowCost 4544 128 5120 (0,0) (225472698952, 96825748474) (226700745015, 100724668899) throughHigh4672 high4544

set_option maxHeartbeats 0 in
private theorem high4416 : highAcc rowCost 4416 128 (226700745015, 100724668899) = (227873496794, 104713001120) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=552) (n:=16)
    (state:=(226700745015, 100724668899)) (result:=(227873496794, 104713001120)) (by decide) (by decide +kernel)

theorem throughHigh4416 : highAcc rowCost 4416 5376 (0,0) = (227873496794, 104713001120) :=
  @joinHigh rowCost 4416 128 5248 (0,0) (226700745015, 100724668899) (227873496794, 104713001120) throughHigh4544 high4416

set_option maxHeartbeats 0 in
private theorem high4288 : highAcc rowCost 4288 128 (227873496794, 104713001120) = (229030078566, 108793471807) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=536) (n:=16)
    (state:=(227873496794, 104713001120)) (result:=(229030078566, 108793471807)) (by decide) (by decide +kernel)

theorem throughHigh4288 : highAcc rowCost 4288 5504 (0,0) = (229030078566, 108793471807) :=
  @joinHigh rowCost 4288 128 5376 (0,0) (227873496794, 104713001120) (229030078566, 108793471807) throughHigh4416 high4288

set_option maxHeartbeats 0 in
private theorem high4160 : highAcc rowCost 4160 128 (229030078566, 108793471807) = (230169538863, 112968859495) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=520) (n:=16)
    (state:=(229030078566, 108793471807)) (result:=(230169538863, 112968859495)) (by decide) (by decide +kernel)

theorem throughHigh4160 : highAcc rowCost 4160 5632 (0,0) = (230169538863, 112968859495) :=
  @joinHigh rowCost 4160 128 5504 (0,0) (229030078566, 108793471807) (230169538863, 112968859495) throughHigh4288 high4160

set_option maxHeartbeats 0 in
private theorem high4032 : highAcc rowCost 4032 128 (230169538863, 112968859495) = (231258840256, 117242190261) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=504) (n:=16)
    (state:=(230169538863, 112968859495)) (result:=(231258840256, 117242190261)) (by decide) (by decide +kernel)

theorem throughHigh4032 : highAcc rowCost 4032 5760 (0,0) = (231258840256, 117242190261) :=
  @joinHigh rowCost 4032 128 5632 (0,0) (230169538863, 112968859495) (231258840256, 117242190261) throughHigh4160 high4032

set_option maxHeartbeats 0 in
private theorem high3904 : highAcc rowCost 3904 128 (231258840256, 117242190261) = (232335573491, 121616670326) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=488) (n:=16)
    (state:=(231258840256, 117242190261)) (result:=(232335573491, 121616670326)) (by decide) (by decide +kernel)

theorem throughHigh3904 : highAcc rowCost 3904 5888 (0,0) = (232335573491, 121616670326) :=
  @joinHigh rowCost 3904 128 5760 (0,0) (231258840256, 117242190261) (232335573491, 121616670326) throughHigh4032 high3904

set_option maxHeartbeats 0 in
private theorem high3776 : highAcc rowCost 3776 128 (232335573491, 121616670326) = (233386267603, 126095610449) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=472) (n:=16)
    (state:=(232335573491, 121616670326)) (result:=(233386267603, 126095610449)) (by decide) (by decide +kernel)

theorem throughHigh3776 : highAcc rowCost 3776 6016 (0,0) = (233386267603, 126095610449) :=
  @joinHigh rowCost 3776 128 5888 (0,0) (232335573491, 121616670326) (233386267603, 126095610449) throughHigh3904 high3776

set_option maxHeartbeats 0 in
private theorem high3648 : highAcc rowCost 3648 128 (233386267603, 126095610449) = (234400020436, 130682645590) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=456) (n:=16)
    (state:=(233386267603, 126095610449)) (result:=(234400020436, 130682645590)) (by decide) (by decide +kernel)

theorem throughHigh3648 : highAcc rowCost 3648 6144 (0,0) = (234400020436, 130682645590) :=
  @joinHigh rowCost 3648 128 6016 (0,0) (233386267603, 126095610449) (234400020436, 130682645590) throughHigh3776 high3648

end OppermannP2.HalfGreaves.MixedFamily.MixedRow46
