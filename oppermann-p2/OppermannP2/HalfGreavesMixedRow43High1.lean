import OppermannP2.HalfGreavesMixedRow43High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (177954149147, 18178843202) = (182153443875, 20311331548) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=992) (n:=16)
    (state:=(177954149147, 18178843202)) (result:=(182153443875, 20311331548)) (by decide) (by decide +kernel)

theorem throughHigh7936 : highAcc rowCost 7936 1664 (0,0) = (182153443875, 20311331548) :=
  @joinHigh rowCost 7936 128 1536 (0,0) (177954149147, 18178843202) (182153443875, 20311331548) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (182153443875, 20311331548) = (186207494917, 22519700062) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=976) (n:=16)
    (state:=(182153443875, 20311331548)) (result:=(186207494917, 22519700062)) (by decide) (by decide +kernel)

theorem throughHigh7808 : highAcc rowCost 7808 1792 (0,0) = (186207494917, 22519700062) :=
  @joinHigh rowCost 7808 128 1664 (0,0) (182153443875, 20311331548) (186207494917, 22519700062) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (186207494917, 22519700062) = (189632943382, 24798877144) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=960) (n:=16)
    (state:=(186207494917, 22519700062)) (result:=(189632943382, 24798877144)) (by decide) (by decide +kernel)

theorem throughHigh7680 : highAcc rowCost 7680 1920 (0,0) = (189632943382, 24798877144) :=
  @joinHigh rowCost 7680 128 1792 (0,0) (186207494917, 22519700062) (189632943382, 24798877144) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (189632943382, 24798877144) = (192813754884, 27147395309) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=944) (n:=16)
    (state:=(189632943382, 24798877144)) (result:=(192813754884, 27147395309)) (by decide) (by decide +kernel)

theorem throughHigh7552 : highAcc rowCost 7552 2048 (0,0) = (192813754884, 27147395309) :=
  @joinHigh rowCost 7552 128 1920 (0,0) (189632943382, 24798877144) (192813754884, 27147395309) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (192813754884, 27147395309) = (195662986812, 29561792723) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=928) (n:=16)
    (state:=(192813754884, 27147395309)) (result:=(195662986812, 29561792723)) (by decide) (by decide +kernel)

theorem throughHigh7424 : highAcc rowCost 7424 2176 (0,0) = (195662986812, 29561792723) :=
  @joinHigh rowCost 7424 128 2048 (0,0) (192813754884, 27147395309) (195662986812, 29561792723) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (195662986812, 29561792723) = (198258908829, 32040786055) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=912) (n:=16)
    (state:=(195662986812, 29561792723)) (result:=(198258908829, 32040786055)) (by decide) (by decide +kernel)

theorem throughHigh7296 : highAcc rowCost 7296 2304 (0,0) = (198258908829, 32040786055) :=
  @joinHigh rowCost 7296 128 2176 (0,0) (195662986812, 29561792723) (198258908829, 32040786055) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (198258908829, 32040786055) = (200647570903, 34582991075) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=896) (n:=16)
    (state:=(198258908829, 32040786055)) (result:=(200647570903, 34582991075)) (by decide) (by decide +kernel)

theorem throughHigh7168 : highAcc rowCost 7168 2432 (0,0) = (200647570903, 34582991075) :=
  @joinHigh rowCost 7168 128 2304 (0,0) (198258908829, 32040786055) (200647570903, 34582991075) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (200647570903, 34582991075) = (202799541384, 37187168746) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=880) (n:=16)
    (state:=(200647570903, 34582991075)) (result:=(202799541384, 37187168746)) (by decide) (by decide +kernel)

theorem throughHigh7040 : highAcc rowCost 7040 2560 (0,0) = (202799541384, 37187168746) :=
  @joinHigh rowCost 7040 128 2432 (0,0) (200647570903, 34582991075) (202799541384, 37187168746) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (202799541384, 37187168746) = (204788507907, 39852317821) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=864) (n:=16)
    (state:=(202799541384, 37187168746)) (result:=(204788507907, 39852317821)) (by decide) (by decide +kernel)

theorem throughHigh6912 : highAcc rowCost 6912 2688 (0,0) = (204788507907, 39852317821) :=
  @joinHigh rowCost 6912 128 2560 (0,0) (202799541384, 37187168746) (204788507907, 39852317821) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (204788507907, 39852317821) = (206616179086, 42577983137) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=848) (n:=16)
    (state:=(204788507907, 39852317821)) (result:=(206616179086, 42577983137)) (by decide) (by decide +kernel)

theorem throughHigh6784 : highAcc rowCost 6784 2816 (0,0) = (206616179086, 42577983137) :=
  @joinHigh rowCost 6784 128 2688 (0,0) (204788507907, 39852317821) (206616179086, 42577983137) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (206616179086, 42577983137) = (208351123056, 45364084415) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=832) (n:=16)
    (state:=(206616179086, 42577983137)) (result:=(208351123056, 45364084415)) (by decide) (by decide +kernel)

theorem throughHigh6656 : highAcc rowCost 6656 2944 (0,0) = (208351123056, 45364084415) :=
  @joinHigh rowCost 6656 128 2816 (0,0) (206616179086, 42577983137) (208351123056, 45364084415) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (208351123056, 45364084415) = (209984125805, 48210844701) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=816) (n:=16)
    (state:=(208351123056, 45364084415)) (result:=(209984125805, 48210844701)) (by decide) (by decide +kernel)

theorem throughHigh6528 : highAcc rowCost 6528 3072 (0,0) = (209984125805, 48210844701) :=
  @joinHigh rowCost 6528 128 2944 (0,0) (208351123056, 45364084415) (209984125805, 48210844701) throughHigh6656 high6528

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
