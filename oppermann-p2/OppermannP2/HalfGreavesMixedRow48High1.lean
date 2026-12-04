import OppermannP2.HalfGreavesMixedRow48High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow48

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6720 : highAcc rowCost 6720 128 (201286687732, 43804203867) = (202906502042, 46499790032) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=840) (n:=16)
    (state:=(201286687732, 43804203867)) (result:=(202906502042, 46499790032)) (by decide) (by decide +kernel)

theorem throughHigh6720 : highAcc rowCost 6720 3200 (0,0) = (202906502042, 46499790032) :=
  @joinHigh rowCost 6720 128 3072 (0,0) (201286687732, 43804203867) (202906502042, 46499790032) throughHigh6848 high6720

set_option maxHeartbeats 0 in
private theorem high6592 : highAcc rowCost 6592 128 (202906502042, 46499790032) = (204457348780, 49253183771) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=824) (n:=16)
    (state:=(202906502042, 46499790032)) (result:=(204457348780, 49253183771)) (by decide) (by decide +kernel)

theorem throughHigh6592 : highAcc rowCost 6592 3328 (0,0) = (204457348780, 49253183771) :=
  @joinHigh rowCost 6592 128 3200 (0,0) (202906502042, 46499790032) (204457348780, 49253183771) throughHigh6720 high6592

set_option maxHeartbeats 0 in
private theorem high6464 : highAcc rowCost 6464 128 (204457348780, 49253183771) = (205925860998, 52064937269) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=808) (n:=16)
    (state:=(204457348780, 49253183771)) (result:=(205925860998, 52064937269)) (by decide) (by decide +kernel)

theorem throughHigh6464 : highAcc rowCost 6464 3456 (0,0) = (205925860998, 52064937269) :=
  @joinHigh rowCost 6464 128 3328 (0,0) (204457348780, 49253183771) (205925860998, 52064937269) throughHigh6592 high6464

set_option maxHeartbeats 0 in
private theorem high6336 : highAcc rowCost 6336 128 (205925860998, 52064937269) = (207332071630, 54935699145) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=792) (n:=16)
    (state:=(205925860998, 52064937269)) (result:=(207332071630, 54935699145)) (by decide) (by decide +kernel)

theorem throughHigh6336 : highAcc rowCost 6336 3584 (0,0) = (207332071630, 54935699145) :=
  @joinHigh rowCost 6336 128 3456 (0,0) (205925860998, 52064937269) (207332071630, 54935699145) throughHigh6464 high6336

set_option maxHeartbeats 0 in
private theorem high6208 : highAcc rowCost 6208 128 (207332071630, 54935699145) = (208671933497, 57866203745) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=776) (n:=16)
    (state:=(207332071630, 54935699145)) (result:=(208671933497, 57866203745)) (by decide) (by decide +kernel)

theorem throughHigh6208 : highAcc rowCost 6208 3712 (0,0) = (208671933497, 57866203745) :=
  @joinHigh rowCost 6208 128 3584 (0,0) (207332071630, 54935699145) (208671933497, 57866203745) throughHigh6336 high6208

set_option maxHeartbeats 0 in
private theorem high6080 : highAcc rowCost 6080 128 (208671933497, 57866203745) = (209948918488, 60857255318) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=760) (n:=16)
    (state:=(208671933497, 57866203745)) (result:=(209948918488, 60857255318)) (by decide) (by decide +kernel)

theorem throughHigh6080 : highAcc rowCost 6080 3840 (0,0) = (209948918488, 60857255318) :=
  @joinHigh rowCost 6080 128 3712 (0,0) (208671933497, 57866203745) (209948918488, 60857255318) throughHigh6208 high6080

set_option maxHeartbeats 0 in
private theorem high5952 : highAcc rowCost 5952 128 (209948918488, 60857255318) = (211307405720, 63910664028) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=744) (n:=16)
    (state:=(209948918488, 60857255318)) (result:=(211307405720, 63910664028)) (by decide) (by decide +kernel)

theorem throughHigh5952 : highAcc rowCost 5952 3968 (0,0) = (211307405720, 63910664028) :=
  @joinHigh rowCost 5952 128 3840 (0,0) (209948918488, 60857255318) (211307405720, 63910664028) throughHigh6080 high5952

set_option maxHeartbeats 0 in
private theorem high5824 : highAcc rowCost 5824 128 (211307405720, 63910664028) = (212678877410, 67028975062) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=728) (n:=16)
    (state:=(211307405720, 63910664028)) (result:=(212678877410, 67028975062)) (by decide) (by decide +kernel)

theorem throughHigh5824 : highAcc rowCost 5824 4096 (0,0) = (212678877410, 67028975062) :=
  @joinHigh rowCost 5824 128 3968 (0,0) (211307405720, 63910664028) (212678877410, 67028975062) throughHigh5952 high5824

set_option maxHeartbeats 0 in
private theorem high5696 : highAcc rowCost 5696 128 (212678877410, 67028975062) = (214046380182, 70214397118) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=712) (n:=16)
    (state:=(212678877410, 67028975062)) (result:=(214046380182, 70214397118)) (by decide) (by decide +kernel)

theorem throughHigh5696 : highAcc rowCost 5696 4224 (0,0) = (214046380182, 70214397118) :=
  @joinHigh rowCost 5696 128 4096 (0,0) (212678877410, 67028975062) (214046380182, 70214397118) throughHigh5824 high5696

set_option maxHeartbeats 0 in
private theorem high5568 : highAcc rowCost 5568 128 (214046380182, 70214397118) = (215422952259, 73468963749) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=696) (n:=16)
    (state:=(214046380182, 70214397118)) (result:=(215422952259, 73468963749)) (by decide) (by decide +kernel)

theorem throughHigh5568 : highAcc rowCost 5568 4352 (0,0) = (215422952259, 73468963749) :=
  @joinHigh rowCost 5568 128 4224 (0,0) (214046380182, 70214397118) (215422952259, 73468963749) throughHigh5696 high5568

set_option maxHeartbeats 0 in
private theorem high5440 : highAcc rowCost 5440 128 (215422952259, 73468963749) = (216797816109, 76794577618) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=680) (n:=16)
    (state:=(215422952259, 73468963749)) (result:=(216797816109, 76794577618)) (by decide) (by decide +kernel)

theorem throughHigh5440 : highAcc rowCost 5440 4480 (0,0) = (216797816109, 76794577618) :=
  @joinHigh rowCost 5440 128 4352 (0,0) (215422952259, 73468963749) (216797816109, 76794577618) throughHigh5568 high5440

set_option maxHeartbeats 0 in
private theorem high5312 : highAcc rowCost 5312 128 (216797816109, 76794577618) = (218117242787, 80193185438) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=664) (n:=16)
    (state:=(216797816109, 76794577618)) (result:=(218117242787, 80193185438)) (by decide) (by decide +kernel)

theorem throughHigh5312 : highAcc rowCost 5312 4608 (0,0) = (218117242787, 80193185438) :=
  @joinHigh rowCost 5312 128 4480 (0,0) (216797816109, 76794577618) (218117242787, 80193185438) throughHigh5440 high5312

set_option maxHeartbeats 0 in
private theorem high5184 : highAcc rowCost 5184 128 (218117242787, 80193185438) = (219429274180, 83666784810) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=648) (n:=16)
    (state:=(218117242787, 80193185438)) (result:=(219429274180, 83666784810)) (by decide) (by decide +kernel)

theorem throughHigh5184 : highAcc rowCost 5184 4736 (0,0) = (219429274180, 83666784810) :=
  @joinHigh rowCost 5184 128 4608 (0,0) (218117242787, 80193185438) (219429274180, 83666784810) throughHigh5312 high5184

set_option maxHeartbeats 0 in
private theorem high5056 : highAcc rowCost 5056 128 (219429274180, 83666784810) = (220730726433, 87217341218) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=632) (n:=16)
    (state:=(219429274180, 83666784810)) (result:=(220730726433, 87217341218)) (by decide) (by decide +kernel)

theorem throughHigh5056 : highAcc rowCost 5056 4864 (0,0) = (220730726433, 87217341218) :=
  @joinHigh rowCost 5056 128 4736 (0,0) (219429274180, 83666784810) (220730726433, 87217341218) throughHigh5184 high5056

set_option maxHeartbeats 0 in
private theorem high4928 : highAcc rowCost 4928 128 (220730726433, 87217341218) = (221977378325, 90846924966) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=616) (n:=16)
    (state:=(220730726433, 87217341218)) (result:=(221977378325, 90846924966)) (by decide) (by decide +kernel)

theorem throughHigh4928 : highAcc rowCost 4928 4992 (0,0) = (221977378325, 90846924966) :=
  @joinHigh rowCost 4928 128 4864 (0,0) (220730726433, 87217341218) (221977378325, 90846924966) throughHigh5056 high4928

set_option maxHeartbeats 0 in
private theorem high4800 : highAcc rowCost 4800 128 (221977378325, 90846924966) = (223206641676, 94557763729) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=600) (n:=16)
    (state:=(221977378325, 90846924966)) (result:=(223206641676, 94557763729)) (by decide) (by decide +kernel)

theorem throughHigh4800 : highAcc rowCost 4800 5120 (0,0) = (223206641676, 94557763729) :=
  @joinHigh rowCost 4800 128 4992 (0,0) (221977378325, 90846924966) (223206641676, 94557763729) throughHigh4928 high4800

set_option maxHeartbeats 0 in
private theorem high4672 : highAcc rowCost 4672 128 (223206641676, 94557763729) = (224422345568, 98352071792) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=584) (n:=16)
    (state:=(223206641676, 94557763729)) (result:=(224422345568, 98352071792)) (by decide) (by decide +kernel)

theorem throughHigh4672 : highAcc rowCost 4672 5248 (0,0) = (224422345568, 98352071792) :=
  @joinHigh rowCost 4672 128 5120 (0,0) (223206641676, 94557763729) (224422345568, 98352071792) throughHigh4800 high4672

set_option maxHeartbeats 0 in
private theorem high4544 : highAcc rowCost 4544 128 (224422345568, 98352071792) = (225583310896, 102232238526) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=568) (n:=16)
    (state:=(224422345568, 98352071792)) (result:=(225583310896, 102232238526)) (by decide) (by decide +kernel)

theorem throughHigh4544 : highAcc rowCost 4544 5376 (0,0) = (225583310896, 102232238526) :=
  @joinHigh rowCost 4544 128 5248 (0,0) (224422345568, 98352071792) (225583310896, 102232238526) throughHigh4672 high4544

set_option maxHeartbeats 0 in
private theorem high4416 : highAcc rowCost 4416 128 (225583310896, 102232238526) = (226728268732, 106200822668) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=552) (n:=16)
    (state:=(225583310896, 102232238526)) (result:=(226728268732, 106200822668)) (by decide) (by decide +kernel)

theorem throughHigh4416 : highAcc rowCost 4416 5504 (0,0) = (226728268732, 106200822668) :=
  @joinHigh rowCost 4416 128 5376 (0,0) (225583310896, 102232238526) (226728268732, 106200822668) throughHigh4544 high4416

set_option maxHeartbeats 0 in
private theorem high4288 : highAcc rowCost 4288 128 (226728268732, 106200822668) = (227856277165, 110260425877) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=536) (n:=16)
    (state:=(226728268732, 106200822668)) (result:=(227856277165, 110260425877)) (by decide) (by decide +kernel)

theorem throughHigh4288 : highAcc rowCost 4288 5632 (0,0) = (227856277165, 110260425877) :=
  @joinHigh rowCost 4288 128 5504 (0,0) (226728268732, 106200822668) (227856277165, 110260425877) throughHigh4416 high4288

set_option maxHeartbeats 0 in
private theorem high4160 : highAcc rowCost 4160 128 (227856277165, 110260425877) = (228934630806, 114413882255) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=520) (n:=16)
    (state:=(227856277165, 110260425877)) (result:=(228934630806, 114413882255)) (by decide) (by decide +kernel)

theorem throughHigh4160 : highAcc rowCost 4160 5760 (0,0) = (228934630806, 114413882255) :=
  @joinHigh rowCost 4160 128 5632 (0,0) (227856277165, 110260425877) (228934630806, 114413882255) throughHigh4288 high4160

set_option maxHeartbeats 0 in
private theorem high4032 : highAcc rowCost 4032 128 (228934630806, 114413882255) = (230000542602, 118664191956) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=504) (n:=16)
    (state:=(228934630806, 114413882255)) (result:=(230000542602, 118664191956)) (by decide) (by decide +kernel)

theorem throughHigh4032 : highAcc rowCost 4032 5888 (0,0) = (230000542602, 118664191956) :=
  @joinHigh rowCost 4032 128 5760 (0,0) (228934630806, 114413882255) (230000542602, 118664191956) throughHigh4160 high4032

set_option maxHeartbeats 0 in
private theorem high3904 : highAcc rowCost 3904 128 (230000542602, 118664191956) = (231040676974, 123014446855) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=488) (n:=16)
    (state:=(230000542602, 118664191956)) (result:=(231040676974, 123014446855)) (by decide) (by decide +kernel)

theorem throughHigh3904 : highAcc rowCost 3904 6016 (0,0) = (231040676974, 123014446855) :=
  @joinHigh rowCost 3904 128 5888 (0,0) (230000542602, 118664191956) (231040676974, 123014446855) throughHigh4032 high3904

set_option maxHeartbeats 0 in
private theorem high3776 : highAcc rowCost 3776 128 (231040676974, 123014446855) = (232044241336, 127468042872) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=472) (n:=16)
    (state:=(231040676974, 123014446855)) (result:=(232044241336, 127468042872)) (by decide) (by decide +kernel)

theorem throughHigh3776 : highAcc rowCost 3776 6144 (0,0) = (232044241336, 127468042872) :=
  @joinHigh rowCost 3776 128 6016 (0,0) (231040676974, 123014446855) (232044241336, 127468042872) throughHigh3904 high3776

end OppermannP2.HalfGreaves.MixedFamily.MixedRow48
