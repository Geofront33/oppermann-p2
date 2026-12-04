import OppermannP2.HalfGreavesMixedRow49High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow49

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (230884020130, 125906185506) = (231871049747, 130399803647) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=464) (n:=16)
    (state:=(230884020130, 125906185506)) (result:=(231871049747, 130399803647)) (by decide) (by decide +kernel)

theorem throughHigh3712 : highAcc rowCost 3712 6272 (0,0) = (231871049747, 130399803647) :=
  @joinHigh rowCost 3712 128 6144 (0,0) (230884020130, 125906185506) (231871049747, 130399803647) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (231871049747, 130399803647) = (232824354028, 135001540040) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=448) (n:=16)
    (state:=(231871049747, 130399803647)) (result:=(232824354028, 135001540040)) (by decide) (by decide +kernel)

theorem throughHigh3584 : highAcc rowCost 3584 6400 (0,0) = (232824354028, 135001540040) :=
  @joinHigh rowCost 3584 128 6272 (0,0) (231871049747, 130399803647) (232824354028, 135001540040) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (232824354028, 135001540040) = (233754795050, 139715337054) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=432) (n:=16)
    (state:=(232824354028, 135001540040)) (result:=(233754795050, 139715337054)) (by decide) (by decide +kernel)

theorem throughHigh3456 : highAcc rowCost 3456 6528 (0,0) = (233754795050, 139715337054) :=
  @joinHigh rowCost 3456 128 6400 (0,0) (232824354028, 135001540040) (233754795050, 139715337054) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (233754795050, 139715337054) = (234674608127, 144545295911) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=416) (n:=16)
    (state:=(233754795050, 139715337054)) (result:=(234674608127, 144545295911)) (by decide) (by decide +kernel)

theorem throughHigh3328 : highAcc rowCost 3328 6656 (0,0) = (234674608127, 144545295911) :=
  @joinHigh rowCost 3328 128 6528 (0,0) (233754795050, 139715337054) (234674608127, 144545295911) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (234674608127, 144545295911) = (235552286478, 149495838981) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=400) (n:=16)
    (state:=(234674608127, 144545295911)) (result:=(235552286478, 149495838981)) (by decide) (by decide +kernel)

theorem throughHigh3200 : highAcc rowCost 3200 6784 (0,0) = (235552286478, 149495838981) :=
  @joinHigh rowCost 3200 128 6656 (0,0) (234674608127, 144545295911) (235552286478, 149495838981) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (235552286478, 149495838981) = (236420608300, 154571713567) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=384) (n:=16)
    (state:=(235552286478, 149495838981)) (result:=(236420608300, 154571713567)) (by decide) (by decide +kernel)

theorem throughHigh3072 : highAcc rowCost 3072 6912 (0,0) = (236420608300, 154571713567) :=
  @joinHigh rowCost 3072 128 6784 (0,0) (235552286478, 149495838981) (236420608300, 154571713567) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (236420608300, 154571713567) = (237317545910, 159778301230) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=368) (n:=16)
    (state:=(236420608300, 154571713567)) (result:=(237317545910, 159778301230)) (by decide) (by decide +kernel)

theorem throughHigh2944 : highAcc rowCost 2944 7040 (0,0) = (237317545910, 159778301230) :=
  @joinHigh rowCost 2944 128 6912 (0,0) (236420608300, 154571713567) (237317545910, 159778301230) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (237317545910, 159778301230) = (238159852604, 165121263093) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=352) (n:=16)
    (state:=(237317545910, 159778301230)) (result:=(238159852604, 165121263093)) (by decide) (by decide +kernel)

theorem throughHigh2816 : highAcc rowCost 2816 7168 (0,0) = (238159852604, 165121263093) :=
  @joinHigh rowCost 2816 128 7040 (0,0) (237317545910, 159778301230) (238159852604, 165121263093) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (238159852604, 165121263093) = (238981993621, 170606612317) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=336) (n:=16)
    (state:=(238159852604, 165121263093)) (result:=(238981993621, 170606612317)) (by decide) (by decide +kernel)

theorem throughHigh2688 : highAcc rowCost 2688 7296 (0,0) = (238981993621, 170606612317) :=
  @joinHigh rowCost 2688 128 7168 (0,0) (238159852604, 165121263093) (238981993621, 170606612317) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (238981993621, 170606612317) = (239798445869, 176240560632) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=320) (n:=16)
    (state:=(238981993621, 170606612317)) (result:=(239798445869, 176240560632)) (by decide) (by decide +kernel)

theorem throughHigh2560 : highAcc rowCost 2560 7424 (0,0) = (239798445869, 176240560632) :=
  @joinHigh rowCost 2560 128 7296 (0,0) (238981993621, 170606612317) (239798445869, 176240560632) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (239798445869, 176240560632) = (240608744010, 182029764081) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=304) (n:=16)
    (state:=(239798445869, 176240560632)) (result:=(240608744010, 182029764081)) (by decide) (by decide +kernel)

theorem throughHigh2432 : highAcc rowCost 2432 7552 (0,0) = (240608744010, 182029764081) :=
  @joinHigh rowCost 2432 128 7424 (0,0) (239798445869, 176240560632) (240608744010, 182029764081) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (240608744010, 182029764081) = (241421286491, 187981408373) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=288) (n:=16)
    (state:=(240608744010, 182029764081)) (result:=(241421286491, 187981408373)) (by decide) (by decide +kernel)

theorem throughHigh2304 : highAcc rowCost 2304 7680 (0,0) = (241421286491, 187981408373) :=
  @joinHigh rowCost 2304 128 7552 (0,0) (240608744010, 182029764081) (241421286491, 187981408373) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (241421286491, 187981408373) = (242381941536, 194106304432) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=272) (n:=16)
    (state:=(241421286491, 187981408373)) (result:=(242381941536, 194106304432)) (by decide) (by decide +kernel)

theorem throughHigh2176 : highAcc rowCost 2176 7808 (0,0) = (242381941536, 194106304432) :=
  @joinHigh rowCost 2176 128 7680 (0,0) (241421286491, 187981408373) (242381941536, 194106304432) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (242381941536, 194106304432) = (243479387708, 200417149442) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=256) (n:=16)
    (state:=(242381941536, 194106304432)) (result:=(243479387708, 200417149442)) (by decide) (by decide +kernel)

theorem throughHigh2048 : highAcc rowCost 2048 7936 (0,0) = (243479387708, 200417149442) :=
  @joinHigh rowCost 2048 128 7808 (0,0) (242381941536, 194106304432) (243479387708, 200417149442) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (243479387708, 200417149442) = (244703547565, 206927373570) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=240) (n:=16)
    (state:=(243479387708, 200417149442)) (result:=(244703547565, 206927373570)) (by decide) (by decide +kernel)

theorem throughHigh1920 : highAcc rowCost 1920 8064 (0,0) = (244703547565, 206927373570) :=
  @joinHigh rowCost 1920 128 7936 (0,0) (243479387708, 200417149442) (244703547565, 206927373570) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (244703547565, 206927373570) = (246045094267, 213651244847) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=224) (n:=16)
    (state:=(244703547565, 206927373570)) (result:=(246045094267, 213651244847)) (by decide) (by decide +kernel)

theorem throughHigh1792 : highAcc rowCost 1792 8192 (0,0) = (246045094267, 213651244847) :=
  @joinHigh rowCost 1792 128 8064 (0,0) (244703547565, 206927373570) (246045094267, 213651244847) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (246045094267, 213651244847) = (247495596710, 220603988871) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=208) (n:=16)
    (state:=(246045094267, 213651244847)) (result:=(247495596710, 220603988871)) (by decide) (by decide +kernel)

theorem throughHigh1664 : highAcc rowCost 1664 8320 (0,0) = (247495596710, 220603988871) :=
  @joinHigh rowCost 1664 128 8192 (0,0) (246045094267, 213651244847) (247495596710, 220603988871) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (247495596710, 220603988871) = (249047267268, 227801919644) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=192) (n:=16)
    (state:=(247495596710, 220603988871)) (result:=(249047267268, 227801919644)) (by decide) (by decide +kernel)

theorem throughHigh1536 : highAcc rowCost 1536 8448 (0,0) = (249047267268, 227801919644) :=
  @joinHigh rowCost 1536 128 8320 (0,0) (247495596710, 220603988871) (249047267268, 227801919644) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (249047267268, 227801919644) = (250692980948, 235262590417) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=176) (n:=16)
    (state:=(249047267268, 227801919644)) (result:=(250692980948, 235262590417)) (by decide) (by decide +kernel)

theorem throughHigh1408 : highAcc rowCost 1408 8576 (0,0) = (250692980948, 235262590417) :=
  @joinHigh rowCost 1408 128 8448 (0,0) (249047267268, 227801919644) (250692980948, 235262590417) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (250692980948, 235262590417) = (252426125149, 243004964568) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=160) (n:=16)
    (state:=(250692980948, 235262590417)) (result:=(252426125149, 243004964568)) (by decide) (by decide +kernel)

theorem throughHigh1280 : highAcc rowCost 1280 8704 (0,0) = (252426125149, 243004964568) :=
  @joinHigh rowCost 1280 128 8576 (0,0) (250692980948, 235262590417) (252426125149, 243004964568) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (252426125149, 243004964568) = (254240496927, 251049608411) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=144) (n:=16)
    (state:=(252426125149, 243004964568)) (result:=(254240496927, 251049608411)) (by decide) (by decide +kernel)

theorem throughHigh1152 : highAcc rowCost 1152 8832 (0,0) = (254240496927, 251049608411) :=
  @joinHigh rowCost 1152 128 8704 (0,0) (252426125149, 243004964568) (254240496927, 251049608411) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (254240496927, 251049608411) = (256130368308, 259418916753) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=128) (n:=16)
    (state:=(254240496927, 251049608411)) (result:=(256130368308, 259418916753)) (by decide) (by decide +kernel)

theorem throughHigh1024 : highAcc rowCost 1024 8960 (0,0) = (256130368308, 259418916753) :=
  @joinHigh rowCost 1024 128 8832 (0,0) (254240496927, 251049608411) (256130368308, 259418916753) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (256130368308, 259418916753) = (258090454949, 268137376536) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=112) (n:=16)
    (state:=(256130368308, 259418916753)) (result:=(258090454949, 268137376536)) (by decide) (by decide +kernel)

theorem throughHigh896 : highAcc rowCost 896 9088 (0,0) = (258090454949, 268137376536) :=
  @joinHigh rowCost 896 128 8960 (0,0) (256130368308, 259418916753) (258090454949, 268137376536) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (258090454949, 268137376536) = (260115900285, 277231875865) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=96) (n:=16)
    (state:=(258090454949, 268137376536)) (result:=(260115900285, 277231875865)) (by decide) (by decide +kernel)

theorem throughHigh768 : highAcc rowCost 768 9216 (0,0) = (260115900285, 277231875865) :=
  @joinHigh rowCost 768 128 9088 (0,0) (258090454949, 268137376536) (260115900285, 277231875865) throughHigh896 high768

end OppermannP2.HalfGreaves.MixedFamily.MixedRow49
