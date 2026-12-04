import OppermannP2.HalfGreavesMixedRow49Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow49

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9856 : highAcc rowCost 9856 128 (0, 0) = (63904847078, 430423418) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1232) (n:=16)
    (state:=(0, 0)) (result:=(63904847078, 430423418)) (by decide) (by decide +kernel)

theorem throughHigh9856 : highAcc rowCost 9856 128 (0,0) = (63904847078, 430423418) :=
  high9856

set_option maxHeartbeats 0 in
private theorem high9728 : highAcc rowCost 9728 128 (63904847078, 430423418) = (81854503117, 1160859064) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1216) (n:=16)
    (state:=(63904847078, 430423418)) (result:=(81854503117, 1160859064)) (by decide) (by decide +kernel)

theorem throughHigh9728 : highAcc rowCost 9728 256 (0,0) = (81854503117, 1160859064) :=
  @joinHigh rowCost 9728 128 128 (0,0) (63904847078, 430423418) (81854503117, 1160859064) throughHigh9856 high9728

set_option maxHeartbeats 0 in
private theorem high9600 : highAcc rowCost 9600 128 (81854503117, 1160859064) = (96666136336, 2071424856) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1200) (n:=16)
    (state:=(81854503117, 1160859064)) (result:=(96666136336, 2071424856)) (by decide) (by decide +kernel)

theorem throughHigh9600 : highAcc rowCost 9600 384 (0,0) = (96666136336, 2071424856) :=
  @joinHigh rowCost 9600 128 256 (0,0) (81854503117, 1160859064) (96666136336, 2071424856) throughHigh9728 high9600

set_option maxHeartbeats 0 in
private theorem high9472 : highAcc rowCost 9472 128 (96666136336, 2071424856) = (117027176117, 3194822061) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1184) (n:=16)
    (state:=(96666136336, 2071424856)) (result:=(117027176117, 3194822061)) (by decide) (by decide +kernel)

theorem throughHigh9472 : highAcc rowCost 9472 512 (0,0) = (117027176117, 3194822061) :=
  @joinHigh rowCost 9472 128 384 (0,0) (96666136336, 2071424856) (117027176117, 3194822061) throughHigh9600 high9472

set_option maxHeartbeats 0 in
private theorem high9344 : highAcc rowCost 9344 128 (117027176117, 3194822061) = (124418988282, 4445731838) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1168) (n:=16)
    (state:=(117027176117, 3194822061)) (result:=(124418988282, 4445731838)) (by decide) (by decide +kernel)

theorem throughHigh9344 : highAcc rowCost 9344 640 (0,0) = (124418988282, 4445731838) :=
  @joinHigh rowCost 9344 128 512 (0,0) (117027176117, 3194822061) (124418988282, 4445731838) throughHigh9472 high9344

set_option maxHeartbeats 0 in
private theorem high9216 : highAcc rowCost 9216 128 (124418988282, 4445731838) = (132512548124, 5820934953) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1152) (n:=16)
    (state:=(124418988282, 4445731838)) (result:=(132512548124, 5820934953)) (by decide) (by decide +kernel)

theorem throughHigh9216 : highAcc rowCost 9216 768 (0,0) = (132512548124, 5820934953) :=
  @joinHigh rowCost 9216 128 640 (0,0) (124418988282, 4445731838) (132512548124, 5820934953) throughHigh9344 high9216

set_option maxHeartbeats 0 in
private theorem high9088 : highAcc rowCost 9088 128 (132512548124, 5820934953) = (141713311051, 7291893003) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1136) (n:=16)
    (state:=(132512548124, 5820934953)) (result:=(141713311051, 7291893003)) (by decide) (by decide +kernel)

theorem throughHigh9088 : highAcc rowCost 9088 896 (0,0) = (141713311051, 7291893003) :=
  @joinHigh rowCost 9088 128 768 (0,0) (132512548124, 5820934953) (141713311051, 7291893003) throughHigh9216 high9088

set_option maxHeartbeats 0 in
private theorem high8960 : highAcc rowCost 8960 128 (141713311051, 7291893003) = (146864090882, 8854184991) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1120) (n:=16)
    (state:=(141713311051, 7291893003)) (result:=(146864090882, 8854184991)) (by decide) (by decide +kernel)

theorem throughHigh8960 : highAcc rowCost 8960 1024 (0,0) = (146864090882, 8854184991) :=
  @joinHigh rowCost 8960 128 896 (0,0) (141713311051, 7291893003) (146864090882, 8854184991) throughHigh9088 high8960

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (146864090882, 8854184991) = (152223685617, 10494640157) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1104) (n:=16)
    (state:=(146864090882, 8854184991)) (result:=(152223685617, 10494640157)) (by decide) (by decide +kernel)

theorem throughHigh8832 : highAcc rowCost 8832 1152 (0,0) = (152223685617, 10494640157) :=
  @joinHigh rowCost 8832 128 1024 (0,0) (146864090882, 8854184991) (152223685617, 10494640157) throughHigh8960 high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (152223685617, 10494640157) = (157306074450, 12202865713) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1088) (n:=16)
    (state:=(152223685617, 10494640157)) (result:=(157306074450, 12202865713)) (by decide) (by decide +kernel)

theorem throughHigh8704 : highAcc rowCost 8704 1280 (0,0) = (157306074450, 12202865713) :=
  @joinHigh rowCost 8704 128 1152 (0,0) (152223685617, 10494640157) (157306074450, 12202865713) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (157306074450, 12202865713) = (162910697586, 13994735950) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1072) (n:=16)
    (state:=(157306074450, 12202865713)) (result:=(162910697586, 13994735950)) (by decide) (by decide +kernel)

theorem throughHigh8576 : highAcc rowCost 8576 1408 (0,0) = (162910697586, 13994735950) :=
  @joinHigh rowCost 8576 128 1280 (0,0) (157306074450, 12202865713) (162910697586, 13994735950) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (162910697586, 13994735950) = (167674670155, 15864958720) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1056) (n:=16)
    (state:=(162910697586, 13994735950)) (result:=(167674670155, 15864958720)) (by decide) (by decide +kernel)

theorem throughHigh8448 : highAcc rowCost 8448 1536 (0,0) = (167674670155, 15864958720) :=
  @joinHigh rowCost 8448 128 1408 (0,0) (162910697586, 13994735950) (167674670155, 15864958720) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (167674670155, 15864958720) = (172147498557, 17808446084) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1040) (n:=16)
    (state:=(167674670155, 15864958720)) (result:=(172147498557, 17808446084)) (by decide) (by decide +kernel)

theorem throughHigh8320 : highAcc rowCost 8320 1664 (0,0) = (172147498557, 17808446084) :=
  @joinHigh rowCost 8320 128 1536 (0,0) (167674670155, 15864958720) (172147498557, 17808446084) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (172147498557, 17808446084) = (175981586071, 19822927913) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1024) (n:=16)
    (state:=(172147498557, 17808446084)) (result:=(175981586071, 19822927913)) (by decide) (by decide +kernel)

theorem throughHigh8192 : highAcc rowCost 8192 1792 (0,0) = (175981586071, 19822927913) :=
  @joinHigh rowCost 8192 128 1664 (0,0) (172147498557, 17808446084) (175981586071, 19822927913) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (175981586071, 19822927913) = (179606641806, 21904154802) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1008) (n:=16)
    (state:=(175981586071, 19822927913)) (result:=(179606641806, 21904154802)) (by decide) (by decide +kernel)

theorem throughHigh8064 : highAcc rowCost 8064 1920 (0,0) = (179606641806, 21904154802) :=
  @joinHigh rowCost 8064 128 1792 (0,0) (175981586071, 19822927913) (179606641806, 21904154802) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (179606641806, 21904154802) = (182725704824, 24049565492) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=992) (n:=16)
    (state:=(179606641806, 21904154802)) (result:=(182725704824, 24049565492)) (by decide) (by decide +kernel)

theorem throughHigh7936 : highAcc rowCost 7936 2048 (0,0) = (182725704824, 24049565492) :=
  @joinHigh rowCost 7936 128 1920 (0,0) (179606641806, 21904154802) (182725704824, 24049565492) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (182725704824, 24049565492) = (185631882494, 26256819731) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=976) (n:=16)
    (state:=(182725704824, 24049565492)) (result:=(185631882494, 26256819731)) (by decide) (by decide +kernel)

theorem throughHigh7808 : highAcc rowCost 7808 2176 (0,0) = (185631882494, 26256819731) :=
  @joinHigh rowCost 7808 128 2048 (0,0) (182725704824, 24049565492) (185631882494, 26256819731) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (185631882494, 26256819731) = (188271682293, 28524179018) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=960) (n:=16)
    (state:=(185631882494, 26256819731)) (result:=(188271682293, 28524179018)) (by decide) (by decide +kernel)

theorem throughHigh7680 : highAcc rowCost 7680 2304 (0,0) = (188271682293, 28524179018) :=
  @joinHigh rowCost 7680 128 2176 (0,0) (185631882494, 26256819731) (188271682293, 28524179018) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (188271682293, 28524179018) = (190678879345, 30850423455) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=944) (n:=16)
    (state:=(188271682293, 28524179018)) (result:=(190678879345, 30850423455)) (by decide) (by decide +kernel)

theorem throughHigh7552 : highAcc rowCost 7552 2432 (0,0) = (190678879345, 30850423455) :=
  @joinHigh rowCost 7552 128 2304 (0,0) (188271682293, 28524179018) (190678879345, 30850423455) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (190678879345, 30850423455) = (192877686909, 33233940529) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=928) (n:=16)
    (state:=(190678879345, 30850423455)) (result:=(192877686909, 33233940529)) (by decide) (by decide +kernel)

theorem throughHigh7424 : highAcc rowCost 7424 2560 (0,0) = (192877686909, 33233940529) :=
  @joinHigh rowCost 7424 128 2432 (0,0) (190678879345, 30850423455) (192877686909, 33233940529) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (192877686909, 33233940529) = (194909997413, 35674004655) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=912) (n:=16)
    (state:=(192877686909, 33233940529)) (result:=(194909997413, 35674004655)) (by decide) (by decide +kernel)

theorem throughHigh7296 : highAcc rowCost 7296 2688 (0,0) = (194909997413, 35674004655) :=
  @joinHigh rowCost 7296 128 2560 (0,0) (192877686909, 33233940529) (194909997413, 35674004655) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (194909997413, 35674004655) = (196802502936, 38169989178) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=896) (n:=16)
    (state:=(194909997413, 35674004655)) (result:=(196802502936, 38169989178)) (by decide) (by decide +kernel)

theorem throughHigh7168 : highAcc rowCost 7168 2816 (0,0) = (196802502936, 38169989178) :=
  @joinHigh rowCost 7168 128 2688 (0,0) (194909997413, 35674004655) (196802502936, 38169989178) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (196802502936, 38169989178) = (198580325410, 40721876044) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=880) (n:=16)
    (state:=(196802502936, 38169989178)) (result:=(198580325410, 40721876044)) (by decide) (by decide +kernel)

theorem throughHigh7040 : highAcc rowCost 7040 2944 (0,0) = (198580325410, 40721876044) :=
  @joinHigh rowCost 7040 128 2816 (0,0) (196802502936, 38169989178) (198580325410, 40721876044) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (198580325410, 40721876044) = (200280254294, 43329771105) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=864) (n:=16)
    (state:=(198580325410, 40721876044)) (result:=(200280254294, 43329771105)) (by decide) (by decide +kernel)

theorem throughHigh6912 : highAcc rowCost 6912 3072 (0,0) = (200280254294, 43329771105) :=
  @joinHigh rowCost 6912 128 2944 (0,0) (198580325410, 40721876044) (200280254294, 43329771105) throughHigh7040 high6912

end OppermannP2.HalfGreaves.MixedFamily.MixedRow49
