import OppermannP2.HalfGreavesMixedRow51Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow51

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9984 : highAcc rowCost 9984 128 (0, 0) = (63272125820, 421916358) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1248) (n:=16)
    (state:=(0, 0)) (result:=(63272125820, 421916358)) (by decide) (by decide +kernel)

theorem throughHigh9984 : highAcc rowCost 9984 128 (0,0) = (63272125820, 421916358) :=
  high9984

set_option maxHeartbeats 0 in
private theorem high9856 : highAcc rowCost 9856 128 (63272125820, 421916358) = (81044062493, 1137849531) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1232) (n:=16)
    (state:=(63272125820, 421916358)) (result:=(81044062493, 1137849531)) (by decide) (by decide +kernel)

theorem throughHigh9856 : highAcc rowCost 9856 256 (0,0) = (81044062493, 1137849531) :=
  @joinHigh rowCost 9856 128 128 (0,0) (63272125820, 421916358) (81044062493, 1137849531) throughHigh9984 high9856

set_option maxHeartbeats 0 in
private theorem high9728 : highAcc rowCost 9728 128 (81044062493, 1137849531) = (95709045877, 2030245174) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1216) (n:=16)
    (state:=(81044062493, 1137849531)) (result:=(95709045877, 2030245174)) (by decide) (by decide +kernel)

theorem throughHigh9728 : highAcc rowCost 9728 384 (0,0) = (95709045877, 2030245174) :=
  @joinHigh rowCost 9728 128 256 (0,0) (81044062493, 1137849531) (95709045877, 2030245174) throughHigh9856 high9728

set_option maxHeartbeats 0 in
private theorem high9600 : highAcc rowCost 9600 128 (95709045877, 2030245174) = (115868491205, 3131109039) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1200) (n:=16)
    (state:=(95709045877, 2030245174)) (result:=(115868491205, 3131109039)) (by decide) (by decide +kernel)

theorem throughHigh9600 : highAcc rowCost 9600 512 (0,0) = (115868491205, 3131109039) :=
  @joinHigh rowCost 9600 128 384 (0,0) (95709045877, 2030245174) (115868491205, 3131109039) throughHigh9728 high9600

set_option maxHeartbeats 0 in
private theorem high9472 : highAcc rowCost 9472 128 (115868491205, 3131109039) = (123187117111, 4356797605) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1184) (n:=16)
    (state:=(115868491205, 3131109039)) (result:=(123187117111, 4356797605)) (by decide) (by decide +kernel)

theorem throughHigh9472 : highAcc rowCost 9472 640 (0,0) = (123187117111, 4356797605) :=
  @joinHigh rowCost 9472 128 512 (0,0) (115868491205, 3131109039) (123187117111, 4356797605) throughHigh9600 high9472

set_option maxHeartbeats 0 in
private theorem high9344 : highAcc rowCost 9344 128 (123187117111, 4356797605) = (131200542697, 5704125944) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1168) (n:=16)
    (state:=(123187117111, 4356797605)) (result:=(131200542697, 5704125944)) (by decide) (by decide +kernel)

theorem throughHigh9344 : highAcc rowCost 9344 768 (0,0) = (131200542697, 5704125944) :=
  @joinHigh rowCost 9344 128 640 (0,0) (123187117111, 4356797605) (131200542697, 5704125944) throughHigh9472 high9344

set_option maxHeartbeats 0 in
private theorem high9216 : highAcc rowCost 9216 128 (131200542697, 5704125944) = (140310208961, 7145106577) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1152) (n:=16)
    (state:=(131200542697, 5704125944)) (result:=(140310208961, 7145106577)) (by decide) (by decide +kernel)

theorem throughHigh9216 : highAcc rowCost 9216 896 (0,0) = (140310208961, 7145106577) :=
  @joinHigh rowCost 9216 128 768 (0,0) (131200542697, 5704125944) (140310208961, 7145106577) throughHigh9344 high9216

set_option maxHeartbeats 0 in
private theorem high9088 : highAcc rowCost 9088 128 (140310208961, 7145106577) = (145409990973, 8675385216) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1136) (n:=16)
    (state:=(140310208961, 7145106577)) (result:=(145409990973, 8675385216)) (by decide) (by decide +kernel)

theorem throughHigh9088 : highAcc rowCost 9088 1024 (0,0) = (145409990973, 8675385216) :=
  @joinHigh rowCost 9088 128 896 (0,0) (140310208961, 7145106577) (145409990973, 8675385216) throughHigh9216 high9088

set_option maxHeartbeats 0 in
private theorem high8960 : highAcc rowCost 8960 128 (145409990973, 8675385216) = (150716520413, 10282037584) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1120) (n:=16)
    (state:=(145409990973, 8675385216)) (result:=(150716520413, 10282037584)) (by decide) (by decide +kernel)

theorem throughHigh8960 : highAcc rowCost 8960 1152 (0,0) = (150716520413, 10282037584) :=
  @joinHigh rowCost 8960 128 1024 (0,0) (145409990973, 8675385216) (150716520413, 10282037584) throughHigh9088 high8960

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (150716520413, 10282037584) = (155748588564, 11954863983) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1104) (n:=16)
    (state:=(150716520413, 10282037584)) (result:=(155748588564, 11954863983)) (by decide) (by decide +kernel)

theorem throughHigh8832 : highAcc rowCost 8832 1280 (0,0) = (155748588564, 11954863983) :=
  @joinHigh rowCost 8832 128 1152 (0,0) (150716520413, 10282037584) (155748588564, 11954863983) throughHigh8960 high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (155748588564, 11954863983) = (161297720382, 13709387463) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1088) (n:=16)
    (state:=(155748588564, 11954863983)) (result:=(161297720382, 13709387463)) (by decide) (by decide +kernel)

theorem throughHigh8704 : highAcc rowCost 8704 1408 (0,0) = (161297720382, 13709387463) :=
  @joinHigh rowCost 8704 128 1280 (0,0) (155748588564, 11954863983) (161297720382, 13709387463) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (161297720382, 13709387463) = (166014524906, 15540401838) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1072) (n:=16)
    (state:=(161297720382, 13709387463)) (result:=(166014524906, 15540401838)) (by decide) (by decide +kernel)

theorem throughHigh8576 : highAcc rowCost 8576 1536 (0,0) = (166014524906, 15540401838) :=
  @joinHigh rowCost 8576 128 1408 (0,0) (161297720382, 13709387463) (166014524906, 15540401838) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (166014524906, 15540401838) = (170443067878, 17442901905) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1056) (n:=16)
    (state:=(166014524906, 15540401838)) (result:=(170443067878, 17442901905)) (by decide) (by decide +kernel)

theorem throughHigh8448 : highAcc rowCost 8448 1664 (0,0) = (170443067878, 17442901905) :=
  @joinHigh rowCost 8448 128 1536 (0,0) (166014524906, 15540401838) (170443067878, 17442901905) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (170443067878, 17442901905) = (174239194130, 19414641681) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1040) (n:=16)
    (state:=(170443067878, 17442901905)) (result:=(174239194130, 19414641681)) (by decide) (by decide +kernel)

theorem throughHigh8320 : highAcc rowCost 8320 1792 (0,0) = (174239194130, 19414641681) :=
  @joinHigh rowCost 8320 128 1664 (0,0) (170443067878, 17442901905) (174239194130, 19414641681) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (174239194130, 19414641681) = (177828358224, 21451438086) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1024) (n:=16)
    (state:=(174239194130, 19414641681)) (result:=(177828358224, 21451438086)) (by decide) (by decide +kernel)

theorem throughHigh8192 : highAcc rowCost 8192 1920 (0,0) = (177828358224, 21451438086) :=
  @joinHigh rowCost 8192 128 1792 (0,0) (174239194130, 19414641681) (177828358224, 21451438086) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (177828358224, 21451438086) = (180916539429, 23550760885) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1008) (n:=16)
    (state:=(177828358224, 21451438086)) (result:=(180916539429, 23550760885)) (by decide) (by decide +kernel)

theorem throughHigh8064 : highAcc rowCost 8064 2048 (0,0) = (180916539429, 23550760885) :=
  @joinHigh rowCost 8064 128 1920 (0,0) (177828358224, 21451438086) (180916539429, 23550760885) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (180916539429, 23550760885) = (183793943063, 25710296202) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=992) (n:=16)
    (state:=(180916539429, 23550760885)) (result:=(183793943063, 25710296202)) (by decide) (by decide +kernel)

theorem throughHigh7936 : highAcc rowCost 7936 2176 (0,0) = (183793943063, 25710296202) :=
  @joinHigh rowCost 7936 128 2048 (0,0) (180916539429, 23550760885) (183793943063, 25710296202) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (183793943063, 25710296202) = (186407606231, 27928318957) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=976) (n:=16)
    (state:=(183793943063, 25710296202)) (result:=(186407606231, 27928318957)) (by decide) (by decide +kernel)

theorem throughHigh7808 : highAcc rowCost 7808 2304 (0,0) = (186407606231, 27928318957) :=
  @joinHigh rowCost 7808 128 2176 (0,0) (183793943063, 25710296202) (186407606231, 27928318957) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (186407606231, 27928318957) = (188790969649, 30203611182) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=960) (n:=16)
    (state:=(186407606231, 27928318957)) (result:=(188790969649, 30203611182)) (by decide) (by decide +kernel)

theorem throughHigh7680 : highAcc rowCost 7680 2432 (0,0) = (188790969649, 30203611182) :=
  @joinHigh rowCost 7680 128 2304 (0,0) (186407606231, 27928318957) (188790969649, 30203611182) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (188790969649, 30203611182) = (190968006841, 32534570575) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=944) (n:=16)
    (state:=(188790969649, 30203611182)) (result:=(190968006841, 32534570575)) (by decide) (by decide +kernel)

theorem throughHigh7552 : highAcc rowCost 7552 2560 (0,0) = (190968006841, 32534570575) :=
  @joinHigh rowCost 7552 128 2432 (0,0) (188790969649, 30203611182) (190968006841, 32534570575) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (190968006841, 32534570575) = (192980195458, 34920461856) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=928) (n:=16)
    (state:=(190968006841, 32534570575)) (result:=(192980195458, 34920461856)) (by decide) (by decide +kernel)

theorem throughHigh7424 : highAcc rowCost 7424 2688 (0,0) = (192980195458, 34920461856) :=
  @joinHigh rowCost 7424 128 2560 (0,0) (190968006841, 32534570575) (192980195458, 34920461856) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (192980195458, 34920461856) = (194853963303, 37360645819) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=912) (n:=16)
    (state:=(192980195458, 34920461856)) (result:=(194853963303, 37360645819)) (by decide) (by decide +kernel)

theorem throughHigh7296 : highAcc rowCost 7296 2816 (0,0) = (194853963303, 37360645819) :=
  @joinHigh rowCost 7296 128 2688 (0,0) (192980195458, 34920461856) (194853963303, 37360645819) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (194853963303, 37360645819) = (196614183574, 39855077445) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=896) (n:=16)
    (state:=(194853963303, 37360645819)) (result:=(196614183574, 39855077445)) (by decide) (by decide +kernel)

theorem throughHigh7168 : highAcc rowCost 7168 2944 (0,0) = (196614183574, 39855077445) :=
  @joinHigh rowCost 7168 128 2816 (0,0) (194853963303, 37360645819) (196614183574, 39855077445) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (196614183574, 39855077445) = (198297281479, 42403831763) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=880) (n:=16)
    (state:=(196614183574, 39855077445)) (result:=(198297281479, 42403831763)) (by decide) (by decide +kernel)

theorem throughHigh7040 : highAcc rowCost 7040 3072 (0,0) = (198297281479, 42403831763) :=
  @joinHigh rowCost 7040 128 2944 (0,0) (196614183574, 39855077445) (198297281479, 42403831763) throughHigh7168 high7040

end OppermannP2.HalfGreaves.MixedFamily.MixedRow51
