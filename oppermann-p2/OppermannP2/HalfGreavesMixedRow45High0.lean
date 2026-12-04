import OppermannP2.HalfGreavesMixedRow45Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow45

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9600 : highAcc rowCost 9600 128 (0, 0) = (65209027631, 448227967) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1200) (n:=16)
    (state:=(0, 0)) (result:=(65209027631, 448227967)) (by decide) (by decide +kernel)

theorem throughHigh9600 : highAcc rowCost 9600 128 (0,0) = (65209027631, 448227967) :=
  high9600

set_option maxHeartbeats 0 in
private theorem high9472 : highAcc rowCost 9472 128 (65209027631, 448227967) = (83525003181, 1209022496) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1184) (n:=16)
    (state:=(65209027631, 448227967)) (result:=(83525003181, 1209022496)) (by decide) (by decide +kernel)

theorem throughHigh9472 : highAcc rowCost 9472 256 (0,0) = (83525003181, 1209022496) :=
  @joinHigh rowCost 9472 128 128 (0,0) (65209027631, 448227967) (83525003181, 1209022496) throughHigh9600 high9472

set_option maxHeartbeats 0 in
private theorem high9344 : highAcc rowCost 9344 128 (83525003181, 1209022496) = (98638914629, 2157633925) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1168) (n:=16)
    (state:=(83525003181, 1209022496)) (result:=(98638914629, 2157633925)) (by decide) (by decide +kernel)

theorem throughHigh9344 : highAcc rowCost 9344 384 (0,0) = (98638914629, 2157633925) :=
  @joinHigh rowCost 9344 128 256 (0,0) (83525003181, 1209022496) (98638914629, 2157633925) throughHigh9472 high9344

set_option maxHeartbeats 0 in
private theorem high9216 : highAcc rowCost 9216 128 (98638914629, 2157633925) = (119415485833, 3328224226) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1152) (n:=16)
    (state:=(98638914629, 2157633925)) (result:=(119415485833, 3328224226)) (by decide) (by decide +kernel)

theorem throughHigh9216 : highAcc rowCost 9216 512 (0,0) = (119415485833, 3328224226) :=
  @joinHigh rowCost 9216 128 384 (0,0) (98638914629, 2157633925) (119415485833, 3328224226) throughHigh9344 high9216

set_option maxHeartbeats 0 in
private theorem high9088 : highAcc rowCost 9088 128 (119415485833, 3328224226) = (126958151308, 4631969571) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1136) (n:=16)
    (state:=(119415485833, 3328224226)) (result:=(126958151308, 4631969571)) (by decide) (by decide +kernel)

theorem throughHigh9088 : highAcc rowCost 9088 640 (0,0) = (126958151308, 4631969571) :=
  @joinHigh rowCost 9088 128 512 (0,0) (119415485833, 3328224226) (126958151308, 4631969571) throughHigh9216 high9088

set_option maxHeartbeats 0 in
private theorem high8960 : highAcc rowCost 8960 128 (126958151308, 4631969571) = (135216885841, 6065582179) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1120) (n:=16)
    (state:=(126958151308, 4631969571)) (result:=(135216885841, 6065582179)) (by decide) (by decide +kernel)

theorem throughHigh8960 : highAcc rowCost 8960 768 (0,0) = (135216885841, 6065582179) :=
  @joinHigh rowCost 8960 128 640 (0,0) (126958151308, 4631969571) (135216885841, 6065582179) throughHigh9088 high8960

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (135216885841, 6065582179) = (144605419440, 7599372241) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1104) (n:=16)
    (state:=(135216885841, 6065582179)) (result:=(144605419440, 7599372241)) (by decide) (by decide +kernel)

theorem throughHigh8832 : highAcc rowCost 8832 896 (0,0) = (144605419440, 7599372241) :=
  @joinHigh rowCost 8832 128 768 (0,0) (135216885841, 6065582179) (144605419440, 7599372241) throughHigh8960 high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (144605419440, 7599372241) = (149861317227, 9228781554) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1088) (n:=16)
    (state:=(144605419440, 7599372241)) (result:=(149861317227, 9228781554)) (by decide) (by decide +kernel)

theorem throughHigh8704 : highAcc rowCost 8704 1024 (0,0) = (149861317227, 9228781554) :=
  @joinHigh rowCost 8704 128 896 (0,0) (144605419440, 7599372241) (149861317227, 9228781554) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (149861317227, 9228781554) = (155330291446, 10940125298) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1072) (n:=16)
    (state:=(149861317227, 9228781554)) (result:=(155330291446, 10940125298)) (by decide) (by decide +kernel)

theorem throughHigh8576 : highAcc rowCost 8576 1152 (0,0) = (155330291446, 10940125298) :=
  @joinHigh rowCost 8576 128 1024 (0,0) (149861317227, 9228781554) (155330291446, 10940125298) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (155330291446, 10940125298) = (160516402500, 12722608273) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1056) (n:=16)
    (state:=(155330291446, 10940125298)) (result:=(160516402500, 12722608273)) (by decide) (by decide +kernel)

theorem throughHigh8448 : highAcc rowCost 8448 1280 (0,0) = (160516402500, 12722608273) :=
  @joinHigh rowCost 8448 128 1152 (0,0) (155330291446, 10940125298) (160516402500, 12722608273) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (160516402500, 12722608273) = (166235405699, 14592844222) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1040) (n:=16)
    (state:=(160516402500, 12722608273)) (result:=(166235405699, 14592844222)) (by decide) (by decide +kernel)

theorem throughHigh8320 : highAcc rowCost 8320 1408 (0,0) = (166235405699, 14592844222) :=
  @joinHigh rowCost 8320 128 1280 (0,0) (160516402500, 12722608273) (166235405699, 14592844222) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (166235405699, 14592844222) = (171096602199, 16545363619) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1024) (n:=16)
    (state:=(166235405699, 14592844222)) (result:=(171096602199, 16545363619)) (by decide) (by decide +kernel)

theorem throughHigh8192 : highAcc rowCost 8192 1536 (0,0) = (171096602199, 16545363619) :=
  @joinHigh rowCost 8192 128 1408 (0,0) (166235405699, 14592844222) (171096602199, 16545363619) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (171096602199, 16545363619) = (175660712813, 18574907840) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1008) (n:=16)
    (state:=(171096602199, 16545363619)) (result:=(175660712813, 18574907840)) (by decide) (by decide +kernel)

theorem throughHigh8064 : highAcc rowCost 8064 1664 (0,0) = (175660712813, 18574907840) :=
  @joinHigh rowCost 8064 128 1536 (0,0) (171096602199, 16545363619) (175660712813, 18574907840) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (175660712813, 18574907840) = (179573047012, 20679159053) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=992) (n:=16)
    (state:=(175660712813, 18574907840)) (result:=(179573047012, 20679159053)) (by decide) (by decide +kernel)

theorem throughHigh7936 : highAcc rowCost 7936 1792 (0,0) = (179573047012, 20679159053) :=
  @joinHigh rowCost 7936 128 1664 (0,0) (175660712813, 18574907840) (179573047012, 20679159053) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (179573047012, 20679159053) = (183272083475, 22853731660) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=976) (n:=16)
    (state:=(179573047012, 20679159053)) (result:=(183272083475, 22853731660)) (by decide) (by decide +kernel)

theorem throughHigh7808 : highAcc rowCost 7808 1920 (0,0) = (183272083475, 22853731660) :=
  @joinHigh rowCost 7808 128 1792 (0,0) (179573047012, 20679159053) (183272083475, 22853731660) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (183272083475, 22853731660) = (186454800840, 25096002339) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=960) (n:=16)
    (state:=(183272083475, 22853731660)) (result:=(186454800840, 25096002339)) (by decide) (by decide +kernel)

theorem throughHigh7680 : highAcc rowCost 7680 2048 (0,0) = (186454800840, 25096002339) :=
  @joinHigh rowCost 7680 128 1920 (0,0) (183272083475, 22853731660) (186454800840, 25096002339) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (186454800840, 25096002339) = (189420288259, 27403578654) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=944) (n:=16)
    (state:=(186454800840, 25096002339)) (result:=(189420288259, 27403578654)) (by decide) (by decide +kernel)

theorem throughHigh7552 : highAcc rowCost 7552 2176 (0,0) = (189420288259, 27403578654) :=
  @joinHigh rowCost 7552 128 2048 (0,0) (186454800840, 25096002339) (189420288259, 27403578654) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (189420288259, 27403578654) = (192113961524, 29774697204) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=928) (n:=16)
    (state:=(189420288259, 27403578654)) (result:=(192113961524, 29774697204)) (by decide) (by decide +kernel)

theorem throughHigh7424 : highAcc rowCost 7424 2304 (0,0) = (192113961524, 29774697204) :=
  @joinHigh rowCost 7424 128 2176 (0,0) (189420288259, 27403578654) (192113961524, 29774697204) throughHigh7552 high7424

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (192113961524, 29774697204) = (194570285046, 32208137486) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=912) (n:=16)
    (state:=(192113961524, 29774697204)) (result:=(194570285046, 32208137486)) (by decide) (by decide +kernel)

theorem throughHigh7296 : highAcc rowCost 7296 2432 (0,0) = (194570285046, 32208137486) :=
  @joinHigh rowCost 7296 128 2304 (0,0) (192113961524, 29774697204) (194570285046, 32208137486) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (194570285046, 32208137486) = (196813966234, 34702269121) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=896) (n:=16)
    (state:=(194570285046, 32208137486)) (result:=(196813966234, 34702269121)) (by decide) (by decide +kernel)

theorem throughHigh7168 : highAcc rowCost 7168 2560 (0,0) = (196813966234, 34702269121) :=
  @joinHigh rowCost 7168 128 2432 (0,0) (194570285046, 32208137486) (196813966234, 34702269121) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (196813966234, 34702269121) = (198887752462, 37256390682) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=880) (n:=16)
    (state:=(196813966234, 34702269121)) (result:=(198887752462, 37256390682)) (by decide) (by decide +kernel)

theorem throughHigh7040 : highAcc rowCost 7040 2688 (0,0) = (198887752462, 37256390682) :=
  @joinHigh rowCost 7040 128 2560 (0,0) (196813966234, 34702269121) (198887752462, 37256390682) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (198887752462, 37256390682) = (200818880547, 39869905858) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=864) (n:=16)
    (state:=(198887752462, 37256390682)) (result:=(200818880547, 39869905858)) (by decide) (by decide +kernel)

theorem throughHigh6912 : highAcc rowCost 6912 2816 (0,0) = (200818880547, 39869905858) :=
  @joinHigh rowCost 6912 128 2688 (0,0) (198887752462, 37256390682) (200818880547, 39869905858) throughHigh7040 high6912

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (200818880547, 39869905858) = (202632985112, 42542857518) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=848) (n:=16)
    (state:=(200818880547, 39869905858)) (result:=(202632985112, 42542857518)) (by decide) (by decide +kernel)

theorem throughHigh6784 : highAcc rowCost 6784 2944 (0,0) = (202632985112, 42542857518) :=
  @joinHigh rowCost 6784 128 2816 (0,0) (200818880547, 39869905858) (202632985112, 42542857518) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (202632985112, 42542857518) = (204367606422, 45275420862) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=832) (n:=16)
    (state:=(202632985112, 42542857518)) (result:=(204367606422, 45275420862)) (by decide) (by decide +kernel)

theorem throughHigh6656 : highAcc rowCost 6656 3072 (0,0) = (204367606422, 45275420862) :=
  @joinHigh rowCost 6656 128 2944 (0,0) (202632985112, 42542857518) (204367606422, 45275420862) throughHigh6784 high6656

end OppermannP2.HalfGreaves.MixedFamily.MixedRow45
