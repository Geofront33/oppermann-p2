import OppermannP2.HalfGreavesMixedRow41Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high9216 : highAcc rowCost 9216 128 (0, 0) = (95131685724, 674692782) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1152) (n:=16)
    (state:=(0, 0)) (result:=(95131685724, 674692782)) (by decide) (by decide +kernel)

theorem throughHigh9216 : highAcc rowCost 9216 128 (0,0) = (95131685724, 674692782) :=
  high9216

set_option maxHeartbeats 0 in
private theorem high9088 : highAcc rowCost 9088 128 (95131685724, 674692782) = (100979315565, 1747858902) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1136) (n:=16)
    (state:=(95131685724, 674692782)) (result:=(100979315565, 1747858902)) (by decide) (by decide +kernel)

theorem throughHigh9088 : highAcc rowCost 9088 256 (0,0) = (100979315565, 1747858902) :=
  @joinHigh rowCost 9088 128 128 (0,0) (95131685724, 674692782) (100979315565, 1747858902) throughHigh9216 high9088

set_option maxHeartbeats 0 in
private theorem high8960 : highAcc rowCost 8960 128 (100979315565, 1747858902) = (110917202578, 2903944760) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1120) (n:=16)
    (state:=(100979315565, 1747858902)) (result:=(110917202578, 2903944760)) (by decide) (by decide +kernel)

theorem throughHigh8960 : highAcc rowCost 8960 384 (0,0) = (110917202578, 2903944760) :=
  @joinHigh rowCost 8960 128 256 (0,0) (100979315565, 1747858902) (110917202578, 2903944760) throughHigh9088 high8960

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (110917202578, 2903944760) = (129562853725, 4213562082) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1104) (n:=16)
    (state:=(110917202578, 2903944760)) (result:=(129562853725, 4213562082)) (by decide) (by decide +kernel)

theorem throughHigh8832 : highAcc rowCost 8832 512 (0,0) = (129562853725, 4213562082) :=
  @joinHigh rowCost 8832 128 384 (0,0) (110917202578, 2903944760) (129562853725, 4213562082) throughHigh8960 high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (129562853725, 4213562082) = (139000663243, 5733043748) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1088) (n:=16)
    (state:=(129562853725, 4213562082)) (result:=(139000663243, 5733043748)) (by decide) (by decide +kernel)

theorem throughHigh8704 : highAcc rowCost 8704 640 (0,0) = (139000663243, 5733043748) :=
  @joinHigh rowCost 8704 128 512 (0,0) (129562853725, 4213562082) (139000663243, 5733043748) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (139000663243, 5733043748) = (150078925528, 7350567256) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1072) (n:=16)
    (state:=(139000663243, 5733043748)) (result:=(150078925528, 7350567256)) (by decide) (by decide +kernel)

theorem throughHigh8576 : highAcc rowCost 8576 768 (0,0) = (150078925528, 7350567256) :=
  @joinHigh rowCost 8576 128 640 (0,0) (139000663243, 5733043748) (150078925528, 7350567256) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (150078925528, 7350567256) = (155458431189, 9066614528) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1056) (n:=16)
    (state:=(150078925528, 7350567256)) (result:=(155458431189, 9066614528)) (by decide) (by decide +kernel)

theorem throughHigh8448 : highAcc rowCost 8448 896 (0,0) = (155458431189, 9066614528) :=
  @joinHigh rowCost 8448 128 768 (0,0) (150078925528, 7350567256) (155458431189, 9066614528) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (155458431189, 9066614528) = (162868993246, 10892010515) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1040) (n:=16)
    (state:=(155458431189, 9066614528)) (result:=(162868993246, 10892010515)) (by decide) (by decide +kernel)

theorem throughHigh8320 : highAcc rowCost 8320 1024 (0,0) = (162868993246, 10892010515) :=
  @joinHigh rowCost 8320 128 896 (0,0) (155458431189, 9066614528) (162868993246, 10892010515) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (162868993246, 10892010515) = (167122239734, 12797238529) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1024) (n:=16)
    (state:=(162868993246, 10892010515)) (result:=(167122239734, 12797238529)) (by decide) (by decide +kernel)

theorem throughHigh8192 : highAcc rowCost 8192 1152 (0,0) = (167122239734, 12797238529) :=
  @joinHigh rowCost 8192 128 1024 (0,0) (162868993246, 10892010515) (167122239734, 12797238529) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (167122239734, 12797238529) = (171266051848, 14775684992) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1008) (n:=16)
    (state:=(167122239734, 12797238529)) (result:=(171266051848, 14775684992)) (by decide) (by decide +kernel)

theorem throughHigh8064 : highAcc rowCost 8064 1280 (0,0) = (171266051848, 14775684992) :=
  @joinHigh rowCost 8064 128 1152 (0,0) (167122239734, 12797238529) (171266051848, 14775684992) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (171266051848, 14775684992) = (176815705911, 16835894565) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=992) (n:=16)
    (state:=(171266051848, 14775684992)) (result:=(176815705911, 16835894565)) (by decide) (by decide +kernel)

theorem throughHigh7936 : highAcc rowCost 7936 1408 (0,0) = (176815705911, 16835894565) :=
  @joinHigh rowCost 7936 128 1280 (0,0) (171266051848, 14775684992) (176815705911, 16835894565) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (176815705911, 16835894565) = (181700552287, 18983632985) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=976) (n:=16)
    (state:=(176815705911, 16835894565)) (result:=(181700552287, 18983632985)) (by decide) (by decide +kernel)

theorem throughHigh7808 : highAcc rowCost 7808 1536 (0,0) = (181700552287, 18983632985) :=
  @joinHigh rowCost 7808 128 1408 (0,0) (176815705911, 16835894565) (181700552287, 18983632985) throughHigh7936 high7808

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
