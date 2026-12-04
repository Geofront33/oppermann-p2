import OppermannP2.HalfGreavesMixedRow39Arithmetic

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high8960 : highAcc rowCost 8960 128 (0, 0) = (97177528428, 704123188) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1120) (n:=16)
    (state:=(0, 0)) (result:=(97177528428, 704123188)) (by decide) (by decide +kernel)

theorem throughHigh8960 : highAcc rowCost 8960 128 (0,0) = (97177528428, 704123188) :=
  high8960

set_option maxHeartbeats 0 in
private theorem high8832 : highAcc rowCost 8832 128 (97177528428, 704123188) = (103150913750, 1824331951) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1104) (n:=16)
    (state:=(97177528428, 704123188)) (result:=(103150913750, 1824331951)) (by decide) (by decide +kernel)

theorem throughHigh8832 : highAcc rowCost 8832 256 (0,0) = (103150913750, 1824331951) :=
  @joinHigh rowCost 8832 128 128 (0,0) (97177528428, 704123188) (103150913750, 1824331951) throughHigh8960 high8832

set_option maxHeartbeats 0 in
private theorem high8704 : highAcc rowCost 8704 128 (103150913750, 1824331951) = (113302518762, 3031382018) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1088) (n:=16)
    (state:=(103150913750, 1824331951)) (result:=(113302518762, 3031382018)) (by decide) (by decide +kernel)

theorem throughHigh8704 : highAcc rowCost 8704 384 (0,0) = (113302518762, 3031382018) :=
  @joinHigh rowCost 8704 128 256 (0,0) (103150913750, 1824331951) (113302518762, 3031382018) throughHigh8832 high8704

set_option maxHeartbeats 0 in
private theorem high8576 : highAcc rowCost 8576 128 (113302518762, 3031382018) = (132349151654, 4399064067) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1072) (n:=16)
    (state:=(113302518762, 3031382018)) (result:=(132349151654, 4399064067)) (by decide) (by decide +kernel)

theorem throughHigh8576 : highAcc rowCost 8576 512 (0,0) = (132349151654, 4399064067) :=
  @joinHigh rowCost 8576 128 384 (0,0) (113302518762, 3031382018) (132349151654, 4399064067) throughHigh8704 high8576

set_option maxHeartbeats 0 in
private theorem high8448 : highAcc rowCost 8448 128 (132349151654, 4399064067) = (141989924819, 5986303728) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1056) (n:=16)
    (state:=(132349151654, 4399064067)) (result:=(141989924819, 5986303728)) (by decide) (by decide +kernel)

theorem throughHigh8448 : highAcc rowCost 8448 640 (0,0) = (141989924819, 5986303728) :=
  @joinHigh rowCost 8448 128 512 (0,0) (132349151654, 4399064067) (141989924819, 5986303728) throughHigh8576 high8448

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (141989924819, 5986303728) = (153306429303, 7676385561) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1040) (n:=16)
    (state:=(141989924819, 5986303728)) (result:=(153306429303, 7676385561)) (by decide) (by decide +kernel)

theorem throughHigh8320 : highAcc rowCost 8320 768 (0,0) = (153306429303, 7676385561) :=
  @joinHigh rowCost 8320 128 640 (0,0) (141989924819, 5986303728) (153306429303, 7676385561) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (153306429303, 7676385561) = (158801623257, 9469871996) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1024) (n:=16)
    (state:=(153306429303, 7676385561)) (result:=(158801623257, 9469871996)) (by decide) (by decide +kernel)

theorem throughHigh8192 : highAcc rowCost 8192 896 (0,0) = (158801623257, 9469871996) :=
  @joinHigh rowCost 8192 128 768 (0,0) (153306429303, 7676385561) (158801623257, 9469871996) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (158801623257, 9469871996) = (166371552240, 11378145949) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=1008) (n:=16)
    (state:=(158801623257, 9469871996)) (result:=(166371552240, 11378145949)) (by decide) (by decide +kernel)

theorem throughHigh8064 : highAcc rowCost 8064 1024 (0,0) = (166371552240, 11378145949) :=
  @joinHigh rowCost 8064 128 896 (0,0) (158801623257, 9469871996) (166371552240, 11378145949) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (166371552240, 11378145949) = (170716266395, 13370415234) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=992) (n:=16)
    (state:=(166371552240, 11378145949)) (result:=(170716266395, 13370415234)) (by decide) (by decide +kernel)

theorem throughHigh7936 : highAcc rowCost 7936 1152 (0,0) = (170716266395, 13370415234) :=
  @joinHigh rowCost 7936 128 1024 (0,0) (166371552240, 11378145949) (170716266395, 13370415234) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (170716266395, 13370415234) = (174949192748, 15439820447) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=976) (n:=16)
    (state:=(170716266395, 13370415234)) (result:=(174949192748, 15439820447)) (by decide) (by decide +kernel)

theorem throughHigh7808 : highAcc rowCost 7808 1280 (0,0) = (174949192748, 15439820447) :=
  @joinHigh rowCost 7808 128 1152 (0,0) (170716266395, 13370415234) (174949192748, 15439820447) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (174949192748, 15439820447) = (180618194210, 17595359556) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=960) (n:=16)
    (state:=(174949192748, 15439820447)) (result:=(180618194210, 17595359556)) (by decide) (by decide +kernel)

theorem throughHigh7680 : highAcc rowCost 7680 1408 (0,0) = (180618194210, 17595359556) :=
  @joinHigh rowCost 7680 128 1280 (0,0) (174949192748, 15439820447) (180618194210, 17595359556) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (180618194210, 17595359556) = (185608091045, 19843130079) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=944) (n:=16)
    (state:=(180618194210, 17595359556)) (result:=(185608091045, 19843130079)) (by decide) (by decide +kernel)

theorem throughHigh7552 : highAcc rowCost 7552 1536 (0,0) = (185608091045, 19843130079) :=
  @joinHigh rowCost 7552 128 1408 (0,0) (180618194210, 17595359556) (185608091045, 19843130079) throughHigh7680 high7552

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
