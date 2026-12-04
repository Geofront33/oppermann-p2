import OppermannP2.HalfGreavesMixedRow44Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow44

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9536 : highAcc rowCost 9536 128 (0, 0) = (65543432901, 452851725) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1192) (n:=16)
    (state:=(0, 0)) (result:=(65543432901, 452851725)) (by decide) (by decide +kernel)

theorem throughHigh9536 : highAcc rowCost 9536 128 (0,0) = (65543432901, 452851725) :=
  high9536

set_option maxHeartbeats 0 in
private theorem high9408 : highAcc rowCost 9408 128 (65543432901, 452851725) = (83953336531, 1221531729) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1176) (n:=16)
    (state:=(65543432901, 452851725)) (result:=(83953336531, 1221531729)) (by decide) (by decide +kernel)

theorem throughHigh9408 : highAcc rowCost 9408 256 (0,0) = (83953336531, 1221531729) :=
  @joinHigh rowCost 9408 128 128 (0,0) (65543432901, 452851725) (83953336531, 1221531729) throughHigh9536 high9408

set_option maxHeartbeats 0 in
private theorem high9280 : highAcc rowCost 9280 128 (83953336531, 1221531729) = (99144755216, 2180027180) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1160) (n:=16)
    (state:=(83953336531, 1221531729)) (result:=(99144755216, 2180027180)) (by decide) (by decide +kernel)

theorem throughHigh9280 : highAcc rowCost 9280 384 (0,0) = (99144755216, 2180027180) :=
  @joinHigh rowCost 9280 128 256 (0,0) (83953336531, 1221531729) (99144755216, 2180027180) throughHigh9408 high9280

set_option maxHeartbeats 0 in
private theorem high9152 : highAcc rowCost 9152 128 (99144755216, 2180027180) = (120027872940, 3362880501) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1144) (n:=16)
    (state:=(99144755216, 2180027180)) (result:=(120027872940, 3362880501)) (by decide) (by decide +kernel)

theorem throughHigh9152 : highAcc rowCost 9152 512 (0,0) = (120027872940, 3362880501) :=
  @joinHigh rowCost 9152 128 384 (0,0) (99144755216, 2180027180) (120027872940, 3362880501) throughHigh9280 high9152

set_option maxHeartbeats 0 in
private theorem high9024 : highAcc rowCost 9024 128 (120027872940, 3362880501) = (127609218750, 4680357915) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1128) (n:=16)
    (state:=(120027872940, 3362880501)) (result:=(127609218750, 4680357915)) (by decide) (by decide +kernel)

theorem throughHigh9024 : highAcc rowCost 9024 640 (0,0) = (127609218750, 4680357915) :=
  @joinHigh rowCost 9024 128 512 (0,0) (120027872940, 3362880501) (127609218750, 4680357915) throughHigh9152 high9024

set_option maxHeartbeats 0 in
private theorem high8896 : highAcc rowCost 8896 128 (127609218750, 4680357915) = (135910305768, 6129154537) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1112) (n:=16)
    (state:=(127609218750, 4680357915)) (result:=(135910305768, 6129154537)) (by decide) (by decide +kernel)

theorem throughHigh8896 : highAcc rowCost 8896 768 (0,0) = (135910305768, 6129154537) :=
  @joinHigh rowCost 8896 128 640 (0,0) (127609218750, 4680357915) (135910305768, 6129154537) throughHigh9024 high8896

set_option maxHeartbeats 0 in
private theorem high8768 : highAcc rowCost 8768 128 (135910305768, 6129154537) = (145346985693, 7679281927) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1096) (n:=16)
    (state:=(135910305768, 6129154537)) (result:=(145346985693, 7679281927)) (by decide) (by decide +kernel)

theorem throughHigh8768 : highAcc rowCost 8768 896 (0,0) = (145346985693, 7679281927) :=
  @joinHigh rowCost 8768 128 768 (0,0) (135910305768, 6129154537) (145346985693, 7679281927) throughHigh8896 high8768

set_option maxHeartbeats 0 in
private theorem high8640 : highAcc rowCost 8640 128 (145346985693, 7679281927) = (150629836803, 9326146767) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1080) (n:=16)
    (state:=(145346985693, 7679281927)) (result:=(150629836803, 9326146767)) (by decide) (by decide +kernel)

theorem throughHigh8640 : highAcc rowCost 8640 1024 (0,0) = (150629836803, 9326146767) :=
  @joinHigh rowCost 8640 128 896 (0,0) (145346985693, 7679281927) (150629836803, 9326146767) throughHigh8768 high8640

set_option maxHeartbeats 0 in
private theorem high8512 : highAcc rowCost 8512 128 (150629836803, 9326146767) = (156126857043, 11055931155) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1064) (n:=16)
    (state:=(150629836803, 9326146767)) (result:=(156126857043, 11055931155)) (by decide) (by decide +kernel)

theorem throughHigh8512 : highAcc rowCost 8512 1152 (0,0) = (156126857043, 11055931155) :=
  @joinHigh rowCost 8512 128 1024 (0,0) (150629836803, 9326146767) (156126857043, 11055931155) throughHigh8640 high8512

set_option maxHeartbeats 0 in
private theorem high8384 : highAcc rowCost 8384 128 (156126857043, 11055931155) = (161339563538, 12857735759) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1048) (n:=16)
    (state:=(156126857043, 11055931155)) (result:=(161339563538, 12857735759)) (by decide) (by decide +kernel)

theorem throughHigh8384 : highAcc rowCost 8384 1280 (0,0) = (161339563538, 12857735759) :=
  @joinHigh rowCost 8384 128 1152 (0,0) (156126857043, 11055931155) (161339563538, 12857735759) throughHigh8512 high8384

set_option maxHeartbeats 0 in
private theorem high8256 : highAcc rowCost 8256 128 (161339563538, 12857735759) = (167087894959, 14748367327) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1032) (n:=16)
    (state:=(161339563538, 12857735759)) (result:=(167087894959, 14748367327)) (by decide) (by decide +kernel)

theorem throughHigh8256 : highAcc rowCost 8256 1408 (0,0) = (167087894959, 14748367327) :=
  @joinHigh rowCost 8256 128 1280 (0,0) (161339563538, 12857735759) (167087894959, 14748367327) throughHigh8384 high8256

set_option maxHeartbeats 0 in
private theorem high8128 : highAcc rowCost 8128 128 (167087894959, 14748367327) = (171974020672, 16722310812) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1016) (n:=16)
    (state:=(167087894959, 14748367327)) (result:=(171974020672, 16722310812)) (by decide) (by decide +kernel)

theorem throughHigh8128 : highAcc rowCost 8128 1536 (0,0) = (171974020672, 16722310812) :=
  @joinHigh rowCost 8128 128 1408 (0,0) (167087894959, 14748367327) (171974020672, 16722310812) throughHigh8256 high8128

set_option maxHeartbeats 0 in
private theorem high8000 : highAcc rowCost 8000 128 (171974020672, 16722310812) = (176561536981, 18774263815) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1000) (n:=16)
    (state:=(171974020672, 16722310812)) (result:=(176561536981, 18774263815)) (by decide) (by decide +kernel)

theorem throughHigh8000 : highAcc rowCost 8000 1664 (0,0) = (176561536981, 18774263815) :=
  @joinHigh rowCost 8000 128 1536 (0,0) (171974020672, 16722310812) (176561536981, 18774263815) throughHigh8128 high8000

set_option maxHeartbeats 0 in
private theorem high7872 : highAcc rowCost 7872 128 (176561536981, 18774263815) = (180493934432, 20901896750) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=984) (n:=16)
    (state:=(176561536981, 18774263815)) (result:=(180493934432, 20901896750)) (by decide) (by decide +kernel)

theorem throughHigh7872 : highAcc rowCost 7872 1792 (0,0) = (180493934432, 20901896750) :=
  @joinHigh rowCost 7872 128 1664 (0,0) (176561536981, 18774263815) (180493934432, 20901896750) throughHigh8000 high7872

set_option maxHeartbeats 0 in
private theorem high7744 : highAcc rowCost 7744 128 (180493934432, 20901896750) = (184211940314, 23100789234) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=968) (n:=16)
    (state:=(180493934432, 20901896750)) (result:=(184211940314, 23100789234)) (by decide) (by decide +kernel)

theorem throughHigh7744 : highAcc rowCost 7744 1920 (0,0) = (184211940314, 23100789234) :=
  @joinHigh rowCost 7744 128 1792 (0,0) (180493934432, 20901896750) (184211940314, 23100789234) throughHigh7872 high7744

set_option maxHeartbeats 0 in
private theorem high7616 : highAcc rowCost 7616 128 (184211940314, 23100789234) = (187410979306, 25368302462) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=952) (n:=16)
    (state:=(184211940314, 23100789234)) (result:=(187410979306, 25368302462)) (by decide) (by decide +kernel)

theorem throughHigh7616 : highAcc rowCost 7616 2048 (0,0) = (187410979306, 25368302462) :=
  @joinHigh rowCost 7616 128 1920 (0,0) (184211940314, 23100789234) (187410979306, 25368302462) throughHigh7744 high7616

set_option maxHeartbeats 0 in
private theorem high7488 : highAcc rowCost 7488 128 (187410979306, 25368302462) = (190391674352, 27702031132) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=936) (n:=16)
    (state:=(187410979306, 25368302462)) (result:=(190391674352, 27702031132)) (by decide) (by decide +kernel)

theorem throughHigh7488 : highAcc rowCost 7488 2176 (0,0) = (190391674352, 27702031132) :=
  @joinHigh rowCost 7488 128 2048 (0,0) (187410979306, 25368302462) (190391674352, 27702031132) throughHigh7616 high7488

set_option maxHeartbeats 0 in
private theorem high7360 : highAcc rowCost 7360 128 (190391674352, 27702031132) = (193099161327, 30100206079) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=920) (n:=16)
    (state:=(190391674352, 27702031132)) (result:=(193099161327, 30100206079)) (by decide) (by decide +kernel)

theorem throughHigh7360 : highAcc rowCost 7360 2304 (0,0) = (193099161327, 30100206079) :=
  @joinHigh rowCost 7360 128 2176 (0,0) (190391674352, 27702031132) (193099161327, 30100206079) throughHigh7488 high7360

set_option maxHeartbeats 0 in
private theorem high7232 : highAcc rowCost 7232 128 (193099161327, 30100206079) = (195568081380, 32561607426) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=904) (n:=16)
    (state:=(193099161327, 30100206079)) (result:=(195568081380, 32561607426)) (by decide) (by decide +kernel)

theorem throughHigh7232 : highAcc rowCost 7232 2432 (0,0) = (195568081380, 32561607426) :=
  @joinHigh rowCost 7232 128 2304 (0,0) (193099161327, 30100206079) (195568081380, 32561607426) throughHigh7360 high7232

set_option maxHeartbeats 0 in
private theorem high7104 : highAcc rowCost 7104 128 (195568081380, 32561607426) = (197823268625, 35084600929) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=888) (n:=16)
    (state:=(195568081380, 32561607426)) (result:=(197823268625, 35084600929)) (by decide) (by decide +kernel)

theorem throughHigh7104 : highAcc rowCost 7104 2560 (0,0) = (197823268625, 35084600929) :=
  @joinHigh rowCost 7104 128 2432 (0,0) (195568081380, 32561607426) (197823268625, 35084600929) throughHigh7232 high7104

set_option maxHeartbeats 0 in
private theorem high6976 : highAcc rowCost 6976 128 (197823268625, 35084600929) = (199907689654, 37668492306) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=872) (n:=16)
    (state:=(197823268625, 35084600929)) (result:=(199907689654, 37668492306)) (by decide) (by decide +kernel)

theorem throughHigh6976 : highAcc rowCost 6976 2688 (0,0) = (199907689654, 37668492306) :=
  @joinHigh rowCost 6976 128 2560 (0,0) (197823268625, 35084600929) (199907689654, 37668492306) throughHigh7104 high6976

set_option maxHeartbeats 0 in
private theorem high6848 : highAcc rowCost 6848 128 (199907689654, 37668492306) = (201848720960, 40312694045) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=856) (n:=16)
    (state:=(199907689654, 37668492306)) (result:=(201848720960, 40312694045)) (by decide) (by decide +kernel)

theorem throughHigh6848 : highAcc rowCost 6848 2816 (0,0) = (201848720960, 40312694045) :=
  @joinHigh rowCost 6848 128 2688 (0,0) (199907689654, 37668492306) (201848720960, 40312694045) throughHigh6976 high6848

set_option maxHeartbeats 0 in
private theorem high6720 : highAcc rowCost 6720 128 (201848720960, 40312694045) = (203672128625, 43017265847) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=840) (n:=16)
    (state:=(201848720960, 40312694045)) (result:=(203672128625, 43017265847)) (by decide) (by decide +kernel)

theorem throughHigh6720 : highAcc rowCost 6720 2944 (0,0) = (203672128625, 43017265847) :=
  @joinHigh rowCost 6720 128 2816 (0,0) (201848720960, 40312694045) (203672128625, 43017265847) throughHigh6848 high6720

set_option maxHeartbeats 0 in
private theorem high6592 : highAcc rowCost 6592 128 (203672128625, 43017265847) = (205415645429, 45782402001) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=824) (n:=16)
    (state:=(203672128625, 43017265847)) (result:=(205415645429, 45782402001)) (by decide) (by decide +kernel)

theorem throughHigh6592 : highAcc rowCost 6592 3072 (0,0) = (205415645429, 45782402001) :=
  @joinHigh rowCost 6592 128 2944 (0,0) (203672128625, 43017265847) (205415645429, 45782402001) throughHigh6720 high6592

end OppermannP2.HalfGreaves.MixedFamily.MixedRow44
