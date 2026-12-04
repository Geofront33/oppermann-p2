import OppermannP2.HalfGreavesMixedRow41High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (181700552287, 18983632985) = (185988253219, 21213805851) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=960) (n:=16)
    (state:=(181700552287, 18983632985)) (result:=(185988253219, 21213805851)) (by decide) (by decide +kernel)

theorem throughHigh7680 : highAcc rowCost 7680 1664 (0,0) = (185988253219, 21213805851) :=
  @joinHigh rowCost 7680 128 1536 (0,0) (181700552287, 18983632985) (185988253219, 21213805851) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (185988253219, 21213805851) = (190127652705, 23524005592) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=944) (n:=16)
    (state:=(185988253219, 21213805851)) (result:=(190127652705, 23524005592)) (by decide) (by decide +kernel)

theorem throughHigh7552 : highAcc rowCost 7552 1792 (0,0) = (190127652705, 23524005592) :=
  @joinHigh rowCost 7552 128 1664 (0,0) (185988253219, 21213805851) (190127652705, 23524005592) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (190127652705, 23524005592) = (193625215874, 25908988360) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=928) (n:=16)
    (state:=(190127652705, 23524005592)) (result:=(193625215874, 25908988360)) (by decide) (by decide +kernel)

theorem throughHigh7424 : highAcc rowCost 7424 1920 (0,0) = (193625215874, 25908988360) :=
  @joinHigh rowCost 7424 128 1792 (0,0) (190127652705, 23524005592) (193625215874, 25908988360) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (193625215874, 25908988360) = (196872991829, 28367280629) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=912) (n:=16)
    (state:=(193625215874, 25908988360)) (result:=(196872991829, 28367280629)) (by decide) (by decide +kernel)

theorem throughHigh7296 : highAcc rowCost 7296 2048 (0,0) = (196872991829, 28367280629) :=
  @joinHigh rowCost 7296 128 1920 (0,0) (193625215874, 25908988360) (196872991829, 28367280629) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (196872991829, 28367280629) = (199782207587, 30895321569) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=896) (n:=16)
    (state:=(196872991829, 28367280629)) (result:=(199782207587, 30895321569)) (by decide) (by decide +kernel)

theorem throughHigh7168 : highAcc rowCost 7168 2176 (0,0) = (199782207587, 30895321569) :=
  @joinHigh rowCost 7168 128 2048 (0,0) (196872991829, 28367280629) (199782207587, 30895321569) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (199782207587, 30895321569) = (202432780593, 33491831071) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=880) (n:=16)
    (state:=(199782207587, 30895321569)) (result:=(202432780593, 33491831071)) (by decide) (by decide +kernel)

theorem throughHigh7040 : highAcc rowCost 7040 2304 (0,0) = (202432780593, 33491831071) :=
  @joinHigh rowCost 7040 128 2176 (0,0) (199782207587, 30895321569) (202432780593, 33491831071) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (202432780593, 33491831071) = (204871730290, 36155424552) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=864) (n:=16)
    (state:=(202432780593, 33491831071)) (result:=(204871730290, 36155424552)) (by decide) (by decide +kernel)

theorem throughHigh6912 : highAcc rowCost 6912 2432 (0,0) = (204871730290, 36155424552) :=
  @joinHigh rowCost 6912 128 2304 (0,0) (202432780593, 33491831071) (204871730290, 36155424552) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (204871730290, 36155424552) = (207069005413, 38884870662) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=848) (n:=16)
    (state:=(204871730290, 36155424552)) (result:=(207069005413, 38884870662)) (by decide) (by decide +kernel)

theorem throughHigh6784 : highAcc rowCost 6784 2560 (0,0) = (207069005413, 38884870662) :=
  @joinHigh rowCost 6784 128 2432 (0,0) (204871730290, 36155424552) (207069005413, 38884870662) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (207069005413, 38884870662) = (209099844916, 41679188816) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=832) (n:=16)
    (state:=(207069005413, 38884870662)) (result:=(209099844916, 41679188816)) (by decide) (by decide +kernel)

theorem throughHigh6656 : highAcc rowCost 6656 2688 (0,0) = (209099844916, 41679188816) :=
  @joinHigh rowCost 6656 128 2560 (0,0) (207069005413, 38884870662) (209099844916, 41679188816) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (209099844916, 41679188816) = (210965993382, 44537972835) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=816) (n:=16)
    (state:=(209099844916, 41679188816)) (result:=(210965993382, 44537972835)) (by decide) (by decide +kernel)

theorem throughHigh6528 : highAcc rowCost 6528 2816 (0,0) = (210965993382, 44537972835) :=
  @joinHigh rowCost 6528 128 2688 (0,0) (209099844916, 41679188816) (210965993382, 44537972835) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (210965993382, 44537972835) = (212737462489, 47461212328) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=800) (n:=16)
    (state:=(210965993382, 44537972835)) (result:=(212737462489, 47461212328)) (by decide) (by decide +kernel)

theorem throughHigh6400 : highAcc rowCost 6400 2944 (0,0) = (212737462489, 47461212328) :=
  @joinHigh rowCost 6400 128 2816 (0,0) (210965993382, 44537972835) (212737462489, 47461212328) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (212737462489, 47461212328) = (214404844243, 50449218269) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=784) (n:=16)
    (state:=(212737462489, 47461212328)) (result:=(214404844243, 50449218269)) (by decide) (by decide +kernel)

theorem throughHigh6272 : highAcc rowCost 6272 3072 (0,0) = (214404844243, 50449218269) :=
  @joinHigh rowCost 6272 128 2944 (0,0) (212737462489, 47461212328) (214404844243, 50449218269) throughHigh6400 high6272

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
