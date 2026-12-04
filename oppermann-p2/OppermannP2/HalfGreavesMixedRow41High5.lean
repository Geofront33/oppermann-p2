import OppermannP2.HalfGreavesMixedRow41High4

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (255680795255, 219969500320) = (256576058438, 227394634773) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=192) (n:=16)
    (state:=(255680795255, 219969500320)) (result:=(256576058438, 227394634773)) (by decide) (by decide +kernel)

theorem throughHigh1536 : highAcc rowCost 1536 7808 (0,0) = (256576058438, 227394634773) :=
  @joinHigh rowCost 1536 128 7680 (0,0) (255680795255, 219969500320) (256576058438, 227394634773) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (256576058438, 227394634773) = (257624770074, 235070617297) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=176) (n:=16)
    (state:=(256576058438, 227394634773)) (result:=(257624770074, 235070617297)) (by decide) (by decide +kernel)

theorem throughHigh1408 : highAcc rowCost 1408 7936 (0,0) = (257624770074, 235070617297) :=
  @joinHigh rowCost 1408 128 7808 (0,0) (256576058438, 227394634773) (257624770074, 235070617297) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (257624770074, 235070617297) = (258815392377, 243017428199) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=160) (n:=16)
    (state:=(257624770074, 235070617297)) (result:=(258815392377, 243017428199)) (by decide) (by decide +kernel)

theorem throughHigh1280 : highAcc rowCost 1280 8064 (0,0) = (258815392377, 243017428199) :=
  @joinHigh rowCost 1280 128 7936 (0,0) (257624770074, 235070617297) (258815392377, 243017428199) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (258815392377, 243017428199) = (260137321069, 251256602085) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=144) (n:=16)
    (state:=(258815392377, 243017428199)) (result:=(260137321069, 251256602085)) (by decide) (by decide +kernel)

theorem throughHigh1152 : highAcc rowCost 1152 8192 (0,0) = (260137321069, 251256602085) :=
  @joinHigh rowCost 1152 128 8064 (0,0) (258815392377, 243017428199) (260137321069, 251256602085) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (260137321069, 251256602085) = (261580998403, 259811462032) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=128) (n:=16)
    (state:=(260137321069, 251256602085)) (result:=(261580998403, 259811462032)) (by decide) (by decide +kernel)

theorem throughHigh1024 : highAcc rowCost 1024 8320 (0,0) = (261580998403, 259811462032) :=
  @joinHigh rowCost 1024 128 8192 (0,0) (260137321069, 251256602085) (261580998403, 259811462032) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (261580998403, 259811462032) = (263137583229, 268707392523) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=112) (n:=16)
    (state:=(261580998403, 259811462032)) (result:=(263137583229, 268707392523)) (by decide) (by decide +kernel)

theorem throughHigh896 : highAcc rowCost 896 8448 (0,0) = (263137583229, 268707392523) :=
  @joinHigh rowCost 896 128 8320 (0,0) (261580998403, 259811462032) (263137583229, 268707392523) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (263137583229, 268707392523) = (264799011253, 277972154675) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=96) (n:=16)
    (state:=(263137583229, 268707392523)) (result:=(264799011253, 277972154675)) (by decide) (by decide +kernel)

theorem throughHigh768 : highAcc rowCost 768 8576 (0,0) = (264799011253, 277972154675) :=
  @joinHigh rowCost 768 128 8448 (0,0) (263137583229, 268707392523) (264799011253, 277972154675) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (264799011253, 277972154675) = (266557871918, 287636258984) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=80) (n:=16)
    (state:=(264799011253, 277972154675)) (result:=(266557871918, 287636258984)) (by decide) (by decide +kernel)

theorem throughHigh640 : highAcc rowCost 640 8704 (0,0) = (266557871918, 287636258984) :=
  @joinHigh rowCost 640 128 8576 (0,0) (264799011253, 277972154675) (266557871918, 287636258984) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (266557871918, 287636258984) = (268407217334, 297733401141) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=64) (n:=16)
    (state:=(266557871918, 287636258984)) (result:=(268407217334, 297733401141)) (by decide) (by decide +kernel)

theorem throughHigh512 : highAcc rowCost 512 8832 (0,0) = (268407217334, 297733401141) :=
  @joinHigh rowCost 512 128 8704 (0,0) (266557871918, 287636258984) (268407217334, 297733401141) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (268407217334, 297733401141) = (270340603205, 308300980608) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=48) (n:=16)
    (state:=(268407217334, 297733401141)) (result:=(270340603205, 308300980608)) (by decide) (by decide +kernel)

theorem throughHigh384 : highAcc rowCost 384 8960 (0,0) = (270340603205, 308300980608) :=
  @joinHigh rowCost 384 128 8832 (0,0) (268407217334, 297733401141) (270340603205, 308300980608) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (270340603205, 308300980608) = (272352088644, 319380727034) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=32) (n:=16)
    (state:=(270340603205, 308300980608)) (result:=(272352088644, 319380727034)) (by decide) (by decide +kernel)

theorem throughHigh256 : highAcc rowCost 256 9088 (0,0) = (272352088644, 319380727034) :=
  @joinHigh rowCost 256 128 8960 (0,0) (270340603205, 308300980608) (272352088644, 319380727034) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (272352088644, 319380727034) = (279438168840, 331173147663) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=16) (n:=16)
    (state:=(272352088644, 319380727034)) (result:=(279438168840, 331173147663)) (by decide) (by decide +kernel)

theorem throughHigh128 : highAcc rowCost 128 9216 (0,0) = (279438168840, 331173147663) :=
  @joinHigh rowCost 128 128 9088 (0,0) (272352088644, 319380727034) (279438168840, 331173147663) throughHigh256 high128

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
