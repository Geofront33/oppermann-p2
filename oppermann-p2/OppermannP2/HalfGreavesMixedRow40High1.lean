import OppermannP2.HalfGreavesMixedRow40High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow40

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (183633536885, 19406238907) = (187966851658, 21687794875) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=944) (n:=16)
    (state:=(183633536885, 19406238907)) (result:=(187966851658, 21687794875)) (by decide) (by decide +kernel)

theorem throughHigh7552 : highAcc rowCost 7552 1664 (0,0) = (187966851658, 21687794875) :=
  @joinHigh rowCost 7552 128 1536 (0,0) (183633536885, 19406238907) (187966851658, 21687794875) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (187966851658, 21687794875) = (192150287308, 24051577434) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=928) (n:=16)
    (state:=(187966851658, 21687794875)) (result:=(192150287308, 24051577434)) (by decide) (by decide +kernel)

theorem throughHigh7424 : highAcc rowCost 7424 1792 (0,0) = (192150287308, 24051577434) :=
  @joinHigh rowCost 7424 128 1664 (0,0) (187966851658, 21687794875) (192150287308, 24051577434) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (192150287308, 24051577434) = (195685058596, 26492254154) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=912) (n:=16)
    (state:=(192150287308, 24051577434)) (result:=(195685058596, 26492254154)) (by decide) (by decide +kernel)

theorem throughHigh7296 : highAcc rowCost 7296 1920 (0,0) = (195685058596, 26492254154) :=
  @joinHigh rowCost 7296 128 1792 (0,0) (192150287308, 24051577434) (195685058596, 26492254154) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (195685058596, 26492254154) = (198967385359, 29008350418) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=896) (n:=16)
    (state:=(195685058596, 26492254154)) (result:=(198967385359, 29008350418)) (by decide) (by decide +kernel)

theorem throughHigh7168 : highAcc rowCost 7168 2048 (0,0) = (198967385359, 29008350418) :=
  @joinHigh rowCost 7168 128 1920 (0,0) (195685058596, 26492254154) (198967385359, 29008350418) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (198967385359, 29008350418) = (201907550221, 31596255399) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=880) (n:=16)
    (state:=(198967385359, 29008350418)) (result:=(201907550221, 31596255399)) (by decide) (by decide +kernel)

theorem throughHigh7040 : highAcc rowCost 7040 2176 (0,0) = (201907550221, 31596255399) :=
  @joinHigh rowCost 7040 128 2048 (0,0) (198967385359, 29008350418) (201907550221, 31596255399) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (201907550221, 31596255399) = (204586320812, 34254692937) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=864) (n:=16)
    (state:=(201907550221, 31596255399)) (result:=(204586320812, 34254692937)) (by decide) (by decide +kernel)

theorem throughHigh6912 : highAcc rowCost 6912 2304 (0,0) = (204586320812, 34254692937) :=
  @joinHigh rowCost 6912 128 2176 (0,0) (201907550221, 31596255399) (204586320812, 34254692937) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (204586320812, 34254692937) = (207051216783, 36982280565) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=848) (n:=16)
    (state:=(204586320812, 34254692937)) (result:=(207051216783, 36982280565)) (by decide) (by decide +kernel)

theorem throughHigh6784 : highAcc rowCost 6784 2432 (0,0) = (207051216783, 36982280565) :=
  @joinHigh rowCost 6784 128 2304 (0,0) (204586320812, 34254692937) (207051216783, 36982280565) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (207051216783, 36982280565) = (209271867172, 39777793427) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=832) (n:=16)
    (state:=(207051216783, 36982280565)) (result:=(209271867172, 39777793427)) (by decide) (by decide +kernel)

theorem throughHigh6656 : highAcc rowCost 6656 2560 (0,0) = (209271867172, 39777793427) :=
  @joinHigh rowCost 6656 128 2432 (0,0) (207051216783, 36982280565) (209271867172, 39777793427) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (209271867172, 39777793427) = (211324311351, 42640264393) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=816) (n:=16)
    (state:=(209271867172, 39777793427)) (result:=(211324311351, 42640264393)) (by decide) (by decide +kernel)

theorem throughHigh6528 : highAcc rowCost 6528 2688 (0,0) = (211324311351, 42640264393) :=
  @joinHigh rowCost 6528 128 2560 (0,0) (209271867172, 39777793427) (211324311351, 42640264393) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (211324311351, 42640264393) = (213210312461, 45569315805) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=800) (n:=16)
    (state:=(211324311351, 42640264393)) (result:=(213210312461, 45569315805)) (by decide) (by decide +kernel)

theorem throughHigh6400 : highAcc rowCost 6400 2816 (0,0) = (213210312461, 45569315805) :=
  @joinHigh rowCost 6400 128 2688 (0,0) (211324311351, 42640264393) (213210312461, 45569315805) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (213210312461, 45569315805) = (215000626983, 48564977004) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=784) (n:=16)
    (state:=(213210312461, 45569315805)) (result:=(215000626983, 48564977004)) (by decide) (by decide +kernel)

theorem throughHigh6272 : highAcc rowCost 6272 2944 (0,0) = (215000626983, 48564977004) :=
  @joinHigh rowCost 6272 128 2816 (0,0) (213210312461, 45569315805) (215000626983, 48564977004) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (215000626983, 48564977004) = (216685746841, 51627608386) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=768) (n:=16)
    (state:=(215000626983, 48564977004)) (result:=(216685746841, 51627608386)) (by decide) (by decide +kernel)

theorem throughHigh6144 : highAcc rowCost 6144 3072 (0,0) = (216685746841, 51627608386) :=
  @joinHigh rowCost 6144 128 2944 (0,0) (215000626983, 48564977004) (216685746841, 51627608386) throughHigh6272 high6144

end OppermannP2.HalfGreaves.MixedFamily.MixedRow40
