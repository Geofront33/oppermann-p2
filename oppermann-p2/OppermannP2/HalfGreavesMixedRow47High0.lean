import OppermannP2.HalfGreavesMixedRow47Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow47

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9728 : highAcc rowCost 9728 128 (0, 0) = (64550350584, 439190394) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1216) (n:=16)
    (state:=(0, 0)) (result:=(64550350584, 439190394)) (by decide) (by decide +kernel)

theorem throughHigh9728 : highAcc rowCost 9728 128 (0,0) = (64550350584, 439190394) :=
  high9728

set_option maxHeartbeats 0 in
private theorem high9600 : highAcc rowCost 9600 128 (64550350584, 439190394) = (82681316280, 1184573683) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1200) (n:=16)
    (state:=(64550350584, 439190394)) (result:=(82681316280, 1184573683)) (by decide) (by decide +kernel)

theorem throughHigh9600 : highAcc rowCost 9600 256 (0,0) = (82681316280, 1184573683) :=
  @joinHigh rowCost 9600 128 128 (0,0) (64550350584, 439190394) (82681316280, 1184573683) throughHigh9728 high9600

set_option maxHeartbeats 0 in
private theorem high9472 : highAcc rowCost 9472 128 (82681316280, 1184573683) = (97642561955, 2113870298) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1184) (n:=16)
    (state:=(82681316280, 1184573683)) (result:=(97642561955, 2113870298)) (by decide) (by decide +kernel)

theorem throughHigh9472 : highAcc rowCost 9472 384 (0,0) = (97642561955, 2113870298) :=
  @joinHigh rowCost 9472 128 256 (0,0) (82681316280, 1184573683) (97642561955, 2113870298) throughHigh9600 high9472

set_option maxHeartbeats 0 in
private theorem high9344 : highAcc rowCost 9344 128 (97642561955, 2113870298) = (118209268805, 3260499905) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1168) (n:=16)
    (state:=(97642561955, 2113870298)) (result:=(118209268805, 3260499905)) (by decide) (by decide +kernel)

theorem throughHigh9344 : highAcc rowCost 9344 512 (0,0) = (118209268805, 3260499905) :=
  @joinHigh rowCost 9344 128 384 (0,0) (97642561955, 2113870298) (118209268805, 3260499905) throughHigh9472 high9344

set_option maxHeartbeats 0 in
private theorem high9216 : highAcc rowCost 9216 128 (118209268805, 3260499905) = (125675745739, 4537417578) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1152) (n:=16)
    (state:=(118209268805, 3260499905)) (result:=(125675745739, 4537417578)) (by decide) (by decide +kernel)

theorem throughHigh9216 : highAcc rowCost 9216 640 (0,0) = (125675745739, 4537417578) :=
  @joinHigh rowCost 9216 128 512 (0,0) (118209268805, 3260499905) (125675745739, 4537417578) throughHigh9344 high9216

set_option maxHeartbeats 0 in
private theorem high9088 : highAcc rowCost 9088 128 (125675745739, 4537417578) = (133851058711, 5941369792) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1136) (n:=16)
    (state:=(125675745739, 4537417578)) (result:=(133851058711, 5941369792)) (by decide) (by decide +kernel)

theorem throughHigh9088 : highAcc rowCost 9088 768 (0,0) = (133851058711, 5941369792) :=
  @joinHigh rowCost 9088 128 640 (0,0) (125675745739, 4537417578) (133851058711, 5941369792) throughHigh9216 high9088

set_option maxHeartbeats 0 in
private theorem high8960 : highAcc rowCost 8960 128 (133851058711, 5941369792) = (143144758637, 7443250927) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1120) (n:=16)
    (state:=(133851058711, 5941369792)) (result:=(143144758637, 7443250927)) (by decide) (by decide +kernel)

theorem throughHigh8960 : highAcc rowCost 8960 896 (0,0) = (143144758637, 7443250927) :=
  @joinHigh rowCost 8960 128 768 (0,0) (133851058711, 5941369792) (143144758637, 7443250927) throughHigh9088 high8960

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (143144758637, 7443250927) = (148347566548, 9038571993) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1104) (n:=16)
    (state:=(143144758637, 7443250927)) (result:=(148347566548, 9038571993)) (by decide) (by decide +kernel)

theorem throughHigh8832 : highAcc rowCost 8832 1024 (0,0) = (148347566548, 9038571993) :=
  @joinHigh rowCost 8832 128 896 (0,0) (143144758637, 7443250927) (148347566548, 9038571993) throughHigh8960 high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (148347566548, 9038571993) = (153761298603, 10713908808) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1088) (n:=16)
    (state:=(148347566548, 9038571993)) (result:=(153761298603, 10713908808)) (by decide) (by decide +kernel)

theorem throughHigh8704 : highAcc rowCost 8704 1152 (0,0) = (153761298603, 10713908808) :=
  @joinHigh rowCost 8704 128 1024 (0,0) (148347566548, 9038571993) (153761298603, 10713908808) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (153761298603, 10713908808) = (158895024697, 12458670152) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1072) (n:=16)
    (state:=(153761298603, 10713908808)) (result:=(158895024697, 12458670152)) (by decide) (by decide +kernel)

theorem throughHigh8576 : highAcc rowCost 8576 1280 (0,0) = (158895024697, 12458670152) :=
  @joinHigh rowCost 8576 128 1152 (0,0) (153761298603, 10713908808) (158895024697, 12458670152) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (158895024697, 12458670152) = (164556260187, 14289093682) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1056) (n:=16)
    (state:=(158895024697, 12458670152)) (result:=(164556260187, 14289093682)) (by decide) (by decide +kernel)

theorem throughHigh8448 : highAcc rowCost 8448 1408 (0,0) = (164556260187, 14289093682) :=
  @joinHigh rowCost 8448 128 1280 (0,0) (158895024697, 12458670152) (164556260187, 14289093682) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (164556260187, 14289093682) = (169368353692, 16199799479) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1040) (n:=16)
    (state:=(164556260187, 14289093682)) (result:=(169368353692, 16199799479)) (by decide) (by decide +kernel)

theorem throughHigh8320 : highAcc rowCost 8320 1536 (0,0) = (169368353692, 16199799479) :=
  @joinHigh rowCost 8320 128 1408 (0,0) (164556260187, 14289093682) (169368353692, 16199799479) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (169368353692, 16199799479) = (173886362179, 18185615149) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1024) (n:=16)
    (state:=(169368353692, 16199799479)) (result:=(173886362179, 18185615149)) (by decide) (by decide +kernel)

theorem throughHigh8192 : highAcc rowCost 8192 1664 (0,0) = (173886362179, 18185615149) :=
  @joinHigh rowCost 8192 128 1536 (0,0) (169368353692, 16199799479) (173886362179, 18185615149) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (173886362179, 18185615149) = (177759177850, 20244246589) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1008) (n:=16)
    (state:=(173886362179, 18185615149)) (result:=(177759177850, 20244246589)) (by decide) (by decide +kernel)

theorem throughHigh8064 : highAcc rowCost 8064 1792 (0,0) = (177759177850, 20244246589) :=
  @joinHigh rowCost 8064 128 1664 (0,0) (173886362179, 18185615149) (177759177850, 20244246589) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (177759177850, 20244246589) = (181420850309, 22371376891) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=992) (n:=16)
    (state:=(177759177850, 20244246589)) (result:=(181420850309, 22371376891)) (by decide) (by decide +kernel)

theorem throughHigh7936 : highAcc rowCost 7936 1920 (0,0) = (181420850309, 22371376891) :=
  @joinHigh rowCost 7936 128 1792 (0,0) (177759177850, 20244246589) (181420850309, 22371376891) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (181420850309, 22371376891) = (184571419014, 24564413743) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=976) (n:=16)
    (state:=(181420850309, 22371376891)) (result:=(184571419014, 24564413743)) (by decide) (by decide +kernel)

theorem throughHigh7808 : highAcc rowCost 7808 2048 (0,0) = (184571419014, 24564413743) :=
  @joinHigh rowCost 7808 128 1920 (0,0) (181420850309, 22371376891) (184571419014, 24564413743) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (184571419014, 24564413743) = (187506952014, 26820990686) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=960) (n:=16)
    (state:=(184571419014, 24564413743)) (result:=(187506952014, 26820990686)) (by decide) (by decide +kernel)

theorem throughHigh7680 : highAcc rowCost 7680 2176 (0,0) = (187506952014, 26820990686) :=
  @joinHigh rowCost 7680 128 2048 (0,0) (184571419014, 24564413743) (187506952014, 26820990686) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (187506952014, 26820990686) = (190173416458, 29139356417) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=944) (n:=16)
    (state:=(187506952014, 26820990686)) (result:=(190173416458, 29139356417)) (by decide) (by decide +kernel)

theorem throughHigh7552 : highAcc rowCost 7552 2304 (0,0) = (190173416458, 29139356417) :=
  @joinHigh rowCost 7552 128 2176 (0,0) (187506952014, 26820990686) (190173416458, 29139356417) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (190173416458, 29139356417) = (192604928631, 31518290151) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=928) (n:=16)
    (state:=(190173416458, 29139356417)) (result:=(192604928631, 31518290151)) (by decide) (by decide +kernel)

theorem throughHigh7424 : highAcc rowCost 7424 2432 (0,0) = (192604928631, 31518290151) :=
  @joinHigh rowCost 7424 128 2304 (0,0) (190173416458, 29139356417) (192604928631, 31518290151) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (192604928631, 31518290151) = (194825946373, 33956169991) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=912) (n:=16)
    (state:=(192604928631, 31518290151)) (result:=(194825946373, 33956169991)) (by decide) (by decide +kernel)

theorem throughHigh7296 : highAcc rowCost 7296 2560 (0,0) = (194825946373, 33956169991) :=
  @joinHigh rowCost 7296 128 2432 (0,0) (192604928631, 31518290151) (194825946373, 33956169991) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (194825946373, 33956169991) = (196878785266, 36452281578) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=896) (n:=16)
    (state:=(194825946373, 33956169991)) (result:=(196878785266, 36452281578)) (by decide) (by decide +kernel)

theorem throughHigh7168 : highAcc rowCost 7168 2688 (0,0) = (196878785266, 36452281578) :=
  @joinHigh rowCost 7168 128 2560 (0,0) (194825946373, 33956169991) (196878785266, 36452281578) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (196878785266, 36452281578) = (198790407006, 39006012507) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=880) (n:=16)
    (state:=(196878785266, 36452281578)) (result:=(198790407006, 39006012507)) (by decide) (by decide +kernel)

theorem throughHigh7040 : highAcc rowCost 7040 2816 (0,0) = (198790407006, 39006012507) :=
  @joinHigh rowCost 7040 128 2688 (0,0) (196878785266, 36452281578) (198790407006, 39006012507) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (198790407006, 39006012507) = (200586187282, 41617373956) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=864) (n:=16)
    (state:=(198790407006, 39006012507)) (result:=(200586187282, 41617373956)) (by decide) (by decide +kernel)

theorem throughHigh6912 : highAcc rowCost 6912 2944 (0,0) = (200586187282, 41617373956) :=
  @joinHigh rowCost 6912 128 2816 (0,0) (198790407006, 39006012507) (200586187282, 41617373956) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (200586187282, 41617373956) = (202303287165, 44286505100) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=848) (n:=16)
    (state:=(200586187282, 41617373956)) (result:=(202303287165, 44286505100)) (by decide) (by decide +kernel)

theorem throughHigh6784 : highAcc rowCost 6784 3072 (0,0) = (202303287165, 44286505100) :=
  @joinHigh rowCost 6784 128 2944 (0,0) (200586187282, 41617373956) (202303287165, 44286505100) throughHigh6912 high6784

end OppermannP2.HalfGreaves.MixedFamily.MixedRow47
