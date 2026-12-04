import OppermannP2.HalfGreavesMixedRow39High3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (250241992124, 154025014435) = (251265630359, 159661153259) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=352) (n:=16)
    (state:=(250241992124, 154025014435)) (result:=(251265630359, 159661153259)) (by decide) (by decide +kernel)

theorem throughHigh2816 : highAcc rowCost 2816 6272 (0,0) = (251265630359, 159661153259) :=
  @joinHigh rowCost 2816 128 6144 (0,0) (250241992124, 154025014435) (251265630359, 159661153259) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (251265630359, 159661153259) = (252264862322, 165449985287) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=336) (n:=16)
    (state:=(251265630359, 159661153259)) (result:=(252264862322, 165449985287)) (by decide) (by decide +kernel)

theorem throughHigh2688 : highAcc rowCost 2688 6400 (0,0) = (252264862322, 165449985287) :=
  @joinHigh rowCost 2688 128 6272 (0,0) (251265630359, 159661153259) (252264862322, 165449985287) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (252264862322, 165449985287) = (253229949649, 171398191134) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=320) (n:=16)
    (state:=(252264862322, 165449985287)) (result:=(253229949649, 171398191134)) (by decide) (by decide +kernel)

theorem throughHigh2560 : highAcc rowCost 2560 6528 (0,0) = (253229949649, 171398191134) :=
  @joinHigh rowCost 2560 128 6400 (0,0) (252264862322, 165449985287) (253229949649, 171398191134) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (253229949649, 171398191134) = (254185696359, 177512857804) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=304) (n:=16)
    (state:=(253229949649, 171398191134)) (result:=(254185696359, 177512857804)) (by decide) (by decide +kernel)

theorem throughHigh2432 : highAcc rowCost 2432 6656 (0,0) = (254185696359, 177512857804) :=
  @joinHigh rowCost 2432 128 6528 (0,0) (253229949649, 171398191134) (254185696359, 177512857804) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (254185696359, 177512857804) = (255105950621, 183801601008) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=288) (n:=16)
    (state:=(254185696359, 177512857804)) (result:=(255105950621, 183801601008)) (by decide) (by decide +kernel)

theorem throughHigh2304 : highAcc rowCost 2304 6784 (0,0) = (255105950621, 183801601008) :=
  @joinHigh rowCost 2304 128 6656 (0,0) (254185696359, 177512857804) (255105950621, 183801601008) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (255105950621, 183801601008) = (256008154600, 190272738921) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=272) (n:=16)
    (state:=(255105950621, 183801601008)) (result:=(256008154600, 190272738921)) (by decide) (by decide +kernel)

theorem throughHigh2176 : highAcc rowCost 2176 6912 (0,0) = (256008154600, 190272738921) :=
  @joinHigh rowCost 2176 128 6784 (0,0) (255105950621, 183801601008) (256008154600, 190272738921) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (256008154600, 190272738921) = (256897144795, 196935110928) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=256) (n:=16)
    (state:=(256008154600, 190272738921)) (result:=(256897144795, 196935110928)) (by decide) (by decide +kernel)

theorem throughHigh2048 : highAcc rowCost 2048 7040 (0,0) = (256897144795, 196935110928) :=
  @joinHigh rowCost 2048 128 6912 (0,0) (256008154600, 190272738921) (256897144795, 196935110928) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (256897144795, 196935110928) = (257791116489, 203799416081) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=240) (n:=16)
    (state:=(256897144795, 196935110928)) (result:=(257791116489, 203799416081)) (by decide) (by decide +kernel)

theorem throughHigh1920 : highAcc rowCost 1920 7168 (0,0) = (257791116489, 203799416081) :=
  @joinHigh rowCost 1920 128 7040 (0,0) (256897144795, 196935110928) (257791116489, 203799416081) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (257791116489, 203799416081) = (258679133158, 210875978967) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=224) (n:=16)
    (state:=(257791116489, 203799416081)) (result:=(258679133158, 210875978967)) (by decide) (by decide +kernel)

theorem throughHigh1792 : highAcc rowCost 1792 7296 (0,0) = (258679133158, 210875978967) :=
  @joinHigh rowCost 1792 128 7168 (0,0) (257791116489, 203799416081) (258679133158, 210875978967) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (258679133158, 210875978967) = (259558860834, 218176133121) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=208) (n:=16)
    (state:=(258679133158, 210875978967)) (result:=(259558860834, 218176133121)) (by decide) (by decide +kernel)

theorem throughHigh1664 : highAcc rowCost 1664 7424 (0,0) = (259558860834, 218176133121) :=
  @joinHigh rowCost 1664 128 7296 (0,0) (258679133158, 210875978967) (259558860834, 218176133121) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (259558860834, 218176133121) = (260614588699, 225716134809) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=192) (n:=16)
    (state:=(259558860834, 218176133121)) (result:=(260614588699, 225716134809)) (by decide) (by decide +kernel)

theorem throughHigh1536 : highAcc rowCost 1536 7552 (0,0) = (260614588699, 225716134809) :=
  @joinHigh rowCost 1536 128 7424 (0,0) (259558860834, 218176133121) (260614588699, 225716134809) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (260614588699, 225716134809) = (261832263704, 233515344404) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=176) (n:=16)
    (state:=(260614588699, 225716134809)) (result:=(261832263704, 233515344404)) (by decide) (by decide +kernel)

theorem throughHigh1408 : highAcc rowCost 1408 7680 (0,0) = (261832263704, 233515344404) :=
  @joinHigh rowCost 1408 128 7552 (0,0) (260614588699, 225716134809) (261832263704, 233515344404) throughHigh1536 high1408

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
