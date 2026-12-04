import OppermannP2.HalfGreavesMixedRow43Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9472 : highAcc rowCost 9472 128 (0, 0) = (93170207668, 647069710) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1184) (n:=16)
    (state:=(0, 0)) (result:=(93170207668, 647069710)) (by decide) (by decide +kernel)

theorem throughHigh9472 : highAcc rowCost 9472 128 (0,0) = (93170207668, 647069710) :=
  high9472

set_option maxHeartbeats 0 in
private theorem high9344 : highAcc rowCost 9344 128 (93170207668, 647069710) = (98897267822, 1676095515) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1168) (n:=16)
    (state:=(93170207668, 647069710)) (result:=(98897267822, 1676095515)) (by decide) (by decide +kernel)

theorem throughHigh9344 : highAcc rowCost 9344 256 (0,0) = (98897267822, 1676095515) :=
  @joinHigh rowCost 9344 128 128 (0,0) (93170207668, 647069710) (98897267822, 1676095515) throughHigh9472 high9344

set_option maxHeartbeats 0 in
private theorem high9216 : highAcc rowCost 9216 128 (98897267822, 1676095515) = (108630249947, 2784378236) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1152) (n:=16)
    (state:=(98897267822, 1676095515)) (result:=(108630249947, 2784378236)) (by decide) (by decide +kernel)

theorem throughHigh9216 : highAcc rowCost 9216 384 (0,0) = (108630249947, 2784378236) :=
  @joinHigh rowCost 9216 128 256 (0,0) (98897267822, 1676095515) (108630249947, 2784378236) throughHigh9344 high9216

set_option maxHeartbeats 0 in
private theorem high9088 : highAcc rowCost 9088 128 (108630249947, 2784378236) = (126891454679, 4039551954) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1136) (n:=16)
    (state:=(108630249947, 2784378236)) (result:=(126891454679, 4039551954)) (by decide) (by decide +kernel)

theorem throughHigh9088 : highAcc rowCost 9088 512 (0,0) = (126891454679, 4039551954) :=
  @joinHigh rowCost 9088 128 384 (0,0) (108630249947, 2784378236) (126891454679, 4039551954) throughHigh9216 high9088

set_option maxHeartbeats 0 in
private theorem high8960 : highAcc rowCost 8960 128 (126891454679, 4039551954) = (136134670187, 5495524393) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1120) (n:=16)
    (state:=(126891454679, 4039551954)) (result:=(136134670187, 5495524393)) (by decide) (by decide +kernel)

theorem throughHigh8960 : highAcc rowCost 8960 640 (0,0) = (136134670187, 5495524393) :=
  @joinHigh rowCost 8960 128 512 (0,0) (126891454679, 4039551954) (136134670187, 5495524393) throughHigh9088 high8960

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (136134670187, 5495524393) = (146984514692, 7045065111) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1104) (n:=16)
    (state:=(136134670187, 5495524393)) (result:=(146984514692, 7045065111)) (by decide) (by decide +kernel)

theorem throughHigh8832 : highAcc rowCost 8832 768 (0,0) = (146984514692, 7045065111) :=
  @joinHigh rowCost 8832 128 640 (0,0) (136134670187, 5495524393) (146984514692, 7045065111) throughHigh8960 high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (146984514692, 7045065111) = (152253102711, 8688584504) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1088) (n:=16)
    (state:=(146984514692, 7045065111)) (result:=(152253102711, 8688584504)) (by decide) (by decide +kernel)

theorem throughHigh8704 : highAcc rowCost 8704 896 (0,0) = (152253102711, 8688584504) :=
  @joinHigh rowCost 8704 128 768 (0,0) (146984514692, 7045065111) (152253102711, 8688584504) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (152253102711, 8688584504) = (159510869674, 10436389577) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1072) (n:=16)
    (state:=(152253102711, 8688584504)) (result:=(159510869674, 10436389577)) (by decide) (by decide +kernel)

theorem throughHigh8576 : highAcc rowCost 8576 1024 (0,0) = (159510869674, 10436389577) :=
  @joinHigh rowCost 8576 128 896 (0,0) (152253102711, 8688584504) (159510869674, 10436389577) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (159510869674, 10436389577) = (163676420358, 12260162217) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1056) (n:=16)
    (state:=(159510869674, 10436389577)) (result:=(163676420358, 12260162217)) (by decide) (by decide +kernel)

theorem throughHigh8448 : highAcc rowCost 8448 1152 (0,0) = (163676420358, 12260162217) :=
  @joinHigh rowCost 8448 128 1024 (0,0) (159510869674, 10436389577) (163676420358, 12260162217) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (163676420358, 12260162217) = (167734793047, 14153522858) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1040) (n:=16)
    (state:=(163676420358, 12260162217)) (result:=(167734793047, 14153522858)) (by decide) (by decide +kernel)

theorem throughHigh8320 : highAcc rowCost 8320 1280 (0,0) = (167734793047, 14153522858) :=
  @joinHigh rowCost 8320 128 1152 (0,0) (163676420358, 12260162217) (167734793047, 14153522858) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (167734793047, 14153522858) = (173170021253, 16124596448) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1024) (n:=16)
    (state:=(167734793047, 14153522858)) (result:=(173170021253, 16124596448)) (by decide) (by decide +kernel)

theorem throughHigh8192 : highAcc rowCost 8192 1408 (0,0) = (173170021253, 16124596448) :=
  @joinHigh rowCost 8192 128 1280 (0,0) (167734793047, 14153522858) (173170021253, 16124596448) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (173170021253, 16124596448) = (177954149147, 18178843202) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1008) (n:=16)
    (state:=(173170021253, 16124596448)) (result:=(177954149147, 18178843202)) (by decide) (by decide +kernel)

theorem throughHigh8064 : highAcc rowCost 8064 1536 (0,0) = (177954149147, 18178843202) :=
  @joinHigh rowCost 8064 128 1408 (0,0) (173170021253, 16124596448) (177954149147, 18178843202) throughHigh8192 high8064

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
