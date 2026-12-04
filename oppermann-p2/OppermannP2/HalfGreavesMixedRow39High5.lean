import OppermannP2.HalfGreavesMixedRow39High4

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (261832263704, 233515344404) = (263199403580, 241594501455) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=160) (n:=16)
    (state:=(261832263704, 233515344404)) (result:=(263199403580, 241594501455)) (by decide) (by decide +kernel)

theorem throughHigh1280 : highAcc rowCost 1280 7808 (0,0) = (263199403580, 241594501455) :=
  @joinHigh rowCost 1280 128 7680 (0,0) (261832263704, 233515344404) (263199403580, 241594501455) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (263199403580, 241594501455) = (264704590502, 249975946302) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=144) (n:=16)
    (state:=(263199403580, 241594501455)) (result:=(264704590502, 249975946302)) (by decide) (by decide +kernel)

theorem throughHigh1152 : highAcc rowCost 1152 7936 (0,0) = (264704590502, 249975946302) :=
  @joinHigh rowCost 1152 128 7808 (0,0) (263199403580, 241594501455) (264704590502, 249975946302) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (264704590502, 249975946302) = (266337575690, 258683861586) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=128) (n:=16)
    (state:=(264704590502, 249975946302)) (result:=(266337575690, 258683861586)) (by decide) (by decide +kernel)

theorem throughHigh1024 : highAcc rowCost 1024 8064 (0,0) = (266337575690, 258683861586) :=
  @joinHigh rowCost 1024 128 7936 (0,0) (264704590502, 249975946302) (266337575690, 258683861586) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (266337575690, 258683861586) = (268088831643, 267744555950) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=112) (n:=16)
    (state:=(266337575690, 258683861586)) (result:=(268088831643, 267744555950)) (by decide) (by decide +kernel)

theorem throughHigh896 : highAcc rowCost 896 8192 (0,0) = (268088831643, 267744555950) :=
  @joinHigh rowCost 896 128 8064 (0,0) (266337575690, 258683861586) (268088831643, 267744555950) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (268088831643, 267744555950) = (269949759314, 277186791229) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=96) (n:=16)
    (state:=(268088831643, 267744555950)) (result:=(269949759314, 277186791229)) (by decide) (by decide +kernel)

theorem throughHigh768 : highAcc rowCost 768 8320 (0,0) = (269949759314, 277186791229) :=
  @joinHigh rowCost 768 128 8192 (0,0) (268088831643, 267744555950) (269949759314, 277186791229) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (269949759314, 277186791229) = (271912404735, 287042167243) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=80) (n:=16)
    (state:=(269949759314, 277186791229)) (result:=(271912404735, 287042167243)) (by decide) (by decide +kernel)

theorem throughHigh640 : highAcc rowCost 640 8448 (0,0) = (271912404735, 287042167243) :=
  @joinHigh rowCost 640 128 8320 (0,0) (269949759314, 277186791229) (271912404735, 287042167243) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (271912404735, 287042167243) = (273969449026, 297345576206) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=64) (n:=16)
    (state:=(271912404735, 287042167243)) (result:=(273969449026, 297345576206)) (by decide) (by decide +kernel)

theorem throughHigh512 : highAcc rowCost 512 8576 (0,0) = (273969449026, 297345576206) :=
  @joinHigh rowCost 512 128 8448 (0,0) (271912404735, 287042167243) (273969449026, 297345576206) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (273969449026, 297345576206) = (276113998669, 308135738586) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=48) (n:=16)
    (state:=(273969449026, 297345576206)) (result:=(276113998669, 308135738586)) (by decide) (by decide +kernel)

theorem throughHigh384 : highAcc rowCost 384 8704 (0,0) = (276113998669, 308135738586) :=
  @joinHigh rowCost 384 128 8576 (0,0) (273969449026, 297345576206) (276113998669, 308135738586) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (276113998669, 308135738586) = (278339708534, 319455849291) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=32) (n:=16)
    (state:=(276113998669, 308135738586)) (result:=(278339708534, 319455849291)) (by decide) (by decide +kernel)

theorem throughHigh256 : highAcc rowCost 256 8832 (0,0) = (278339708534, 319455849291) :=
  @joinHigh rowCost 256 128 8704 (0,0) (276113998669, 308135738586) (278339708534, 319455849291) throughHigh384 high256

set_option maxHeartbeats 0 in
private theorem high128 : highAcc rowCost 128 128 (278339708534, 319455849291) = (280640718869, 331354361835) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=16) (n:=16)
    (state:=(278339708534, 319455849291)) (result:=(280640718869, 331354361835)) (by decide) (by decide +kernel)

theorem throughHigh128 : highAcc rowCost 128 8960 (0,0) = (280640718869, 331354361835) :=
  @joinHigh rowCost 128 128 8832 (0,0) (278339708534, 319455849291) (280640718869, 331354361835) throughHigh256 high128

set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (280640718869, 331354361835) = (288985581977, 344078537295) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=0) (n:=16)
    (state:=(280640718869, 331354361835)) (result:=(288985581977, 344078537295)) (by decide) (by decide +kernel)

theorem throughHigh0 : highAcc rowCost 0 9088 (0,0) = (288985581977, 344078537295) :=
  @joinHigh rowCost 0 128 8960 (0,0) (280640718869, 331354361835) (288985581977, 344078537295) throughHigh128 high0

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
