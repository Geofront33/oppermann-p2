import OppermannP2.HalfGreavesMixedRow51High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow51

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (228598039732, 122869501076) = (229575296779, 127233870615) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=480) (n:=16)
    (state:=(228598039732, 122869501076)) (result:=(229575296779, 127233870615)) (by decide) (by decide +kernel)

theorem throughHigh3840 : highAcc rowCost 3840 6272 (0,0) = (229575296779, 127233870615) :=
  @joinHigh rowCost 3840 128 6144 (0,0) (228598039732, 122869501076) (229575296779, 127233870615) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (229575296779, 127233870615) = (230519162404, 131701562944) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=464) (n:=16)
    (state:=(229575296779, 127233870615)) (result:=(230519162404, 131701562944)) (by decide) (by decide +kernel)

theorem throughHigh3712 : highAcc rowCost 3712 6400 (0,0) = (230519162404, 131701562944) :=
  @joinHigh rowCost 3712 128 6272 (0,0) (229575296779, 127233870615) (230519162404, 131701562944) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (230519162404, 131701562944) = (231440391139, 136276256506) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=448) (n:=16)
    (state:=(230519162404, 131701562944)) (result:=(231440391139, 136276256506)) (by decide) (by decide +kernel)

theorem throughHigh3584 : highAcc rowCost 3584 6528 (0,0) = (231440391139, 136276256506) :=
  @joinHigh rowCost 3584 128 6400 (0,0) (230519162404, 131701562944) (231440391139, 136276256506) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (231440391139, 136276256506) = (232351097155, 140961770250) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=432) (n:=16)
    (state:=(231440391139, 136276256506)) (result:=(232351097155, 140961770250)) (by decide) (by decide +kernel)

theorem throughHigh3456 : highAcc rowCost 3456 6656 (0,0) = (232351097155, 140961770250) :=
  @joinHigh rowCost 3456 128 6528 (0,0) (231440391139, 136276256506) (232351097155, 140961770250) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (232351097155, 140961770250) = (233220085622, 145762219576) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=416) (n:=16)
    (state:=(232351097155, 140961770250)) (result:=(233220085622, 145762219576)) (by decide) (by decide +kernel)

theorem throughHigh3328 : highAcc rowCost 3328 6784 (0,0) = (233220085622, 145762219576) :=
  @joinHigh rowCost 3328 128 6656 (0,0) (232351097155, 140961770250) (233220085622, 145762219576) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (233220085622, 145762219576) = (234079810198, 150682018187) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=400) (n:=16)
    (state:=(233220085622, 145762219576)) (result:=(234079810198, 150682018187)) (by decide) (by decide +kernel)

theorem throughHigh3200 : highAcc rowCost 3200 6912 (0,0) = (234079810198, 150682018187) :=
  @joinHigh rowCost 3200 128 6784 (0,0) (233220085622, 145762219576) (234079810198, 150682018187) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (234079810198, 150682018187) = (234967867238, 155726175732) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=384) (n:=16)
    (state:=(234079810198, 150682018187)) (result:=(234967867238, 155726175732)) (by decide) (by decide +kernel)

theorem throughHigh3072 : highAcc rowCost 3072 7040 (0,0) = (234967867238, 155726175732) :=
  @joinHigh rowCost 3072 128 6912 (0,0) (234079810198, 150682018187) (234967867238, 155726175732) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (234967867238, 155726175732) = (235801834261, 160899951685) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=368) (n:=16)
    (state:=(234967867238, 155726175732)) (result:=(235801834261, 160899951685)) (by decide) (by decide +kernel)

theorem throughHigh2944 : highAcc rowCost 2944 7168 (0,0) = (235801834261, 160899951685) :=
  @joinHigh rowCost 2944 128 7040 (0,0) (234967867238, 155726175732) (235801834261, 160899951685) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (235801834261, 160899951685) = (236615835269, 166208922828) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=352) (n:=16)
    (state:=(235801834261, 160899951685)) (result:=(236615835269, 166208922828)) (by decide) (by decide +kernel)

theorem throughHigh2816 : highAcc rowCost 2816 7296 (0,0) = (236615835269, 166208922828) :=
  @joinHigh rowCost 2816 128 7168 (0,0) (235801834261, 160899951685) (236615835269, 166208922828) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (236615835269, 166208922828) = (237424203831, 171658831978) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=336) (n:=16)
    (state:=(236615835269, 166208922828)) (result:=(237424203831, 171658831978)) (by decide) (by decide +kernel)

theorem throughHigh2688 : highAcc rowCost 2688 7424 (0,0) = (237424203831, 171658831978) :=
  @joinHigh rowCost 2688 128 7296 (0,0) (236615835269, 166208922828) (237424203831, 171658831978) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (237424203831, 171658831978) = (238226479218, 177255822790) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=320) (n:=16)
    (state:=(237424203831, 171658831978)) (result:=(238226479218, 177255822790)) (by decide) (by decide +kernel)

theorem throughHigh2560 : highAcc rowCost 2560 7552 (0,0) = (238226479218, 177255822790) :=
  @joinHigh rowCost 2560 128 7424 (0,0) (237424203831, 171658831978) (238226479218, 177255822790) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (238226479218, 177255822790) = (239030976723, 183006518471) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=304) (n:=16)
    (state:=(238226479218, 177255822790)) (result:=(239030976723, 183006518471)) (by decide) (by decide +kernel)

theorem throughHigh2432 : highAcc rowCost 2432 7680 (0,0) = (239030976723, 183006518471) :=
  @joinHigh rowCost 2432 128 7552 (0,0) (238226479218, 177255822790) (239030976723, 183006518471) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (239030976723, 183006518471) = (239982120333, 188921006247) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=288) (n:=16)
    (state:=(239030976723, 183006518471)) (result:=(239982120333, 188921006247)) (by decide) (by decide +kernel)

theorem throughHigh2304 : highAcc rowCost 2304 7808 (0,0) = (239982120333, 188921006247) :=
  @joinHigh rowCost 2304 128 7680 (0,0) (239030976723, 183006518471) (239982120333, 188921006247) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (239982120333, 188921006247) = (241068700701, 195011146987) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=272) (n:=16)
    (state:=(239982120333, 188921006247)) (result:=(241068700701, 195011146987)) (by decide) (by decide +kernel)

theorem throughHigh2176 : highAcc rowCost 2176 7936 (0,0) = (241068700701, 195011146987) :=
  @joinHigh rowCost 2176 128 7808 (0,0) (239982120333, 188921006247) (241068700701, 195011146987) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (241068700701, 195011146987) = (242280740163, 201289453039) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=256) (n:=16)
    (state:=(241068700701, 195011146987)) (result:=(242280740163, 201289453039)) (by decide) (by decide +kernel)

theorem throughHigh2048 : highAcc rowCost 2048 8064 (0,0) = (242280740163, 201289453039) :=
  @joinHigh rowCost 2048 128 7936 (0,0) (241068700701, 195011146987) (242280740163, 201289453039) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (242280740163, 201289453039) = (243609004224, 207769181368) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=240) (n:=16)
    (state:=(242280740163, 201289453039)) (result:=(243609004224, 207769181368)) (by decide) (by decide +kernel)

theorem throughHigh1920 : highAcc rowCost 1920 8192 (0,0) = (243609004224, 207769181368) :=
  @joinHigh rowCost 1920 128 8064 (0,0) (242280740163, 201289453039) (243609004224, 207769181368) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (243609004224, 207769181368) = (245045145257, 214464439533) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=224) (n:=16)
    (state:=(243609004224, 207769181368)) (result:=(245045145257, 214464439533)) (by decide) (by decide +kernel)

theorem throughHigh1792 : highAcc rowCost 1792 8320 (0,0) = (245045145257, 214464439533) :=
  @joinHigh rowCost 1792 128 8192 (0,0) (243609004224, 207769181368) (245045145257, 214464439533) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (245045145257, 214464439533) = (246581452740, 221390300558) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=208) (n:=16)
    (state:=(245045145257, 214464439533)) (result:=(246581452740, 221390300558)) (by decide) (by decide +kernel)

theorem throughHigh1664 : highAcc rowCost 1664 8448 (0,0) = (246581452740, 221390300558) :=
  @joinHigh rowCost 1664 128 8320 (0,0) (245045145257, 214464439533) (246581452740, 221390300558) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (246581452740, 221390300558) = (248210872226, 228562934953) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=192) (n:=16)
    (state:=(246581452740, 221390300558)) (result:=(248210872226, 228562934953)) (by decide) (by decide +kernel)

theorem throughHigh1536 : highAcc rowCost 1536 8576 (0,0) = (248210872226, 228562934953) :=
  @joinHigh rowCost 1536 128 8448 (0,0) (246581452740, 221390300558) (248210872226, 228562934953) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (248210872226, 228562934953) = (249926856584, 235999759397) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=176) (n:=16)
    (state:=(248210872226, 228562934953)) (result:=(249926856584, 235999759397)) (by decide) (by decide +kernel)

theorem throughHigh1408 : highAcc rowCost 1408 8704 (0,0) = (249926856584, 235999759397) :=
  @joinHigh rowCost 1408 128 8576 (0,0) (248210872226, 228562934953) (249926856584, 235999759397) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (249926856584, 235999759397) = (251723264284, 243719603260) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=160) (n:=16)
    (state:=(249926856584, 235999759397)) (result:=(251723264284, 243719603260)) (by decide) (by decide +kernel)

theorem throughHigh1280 : highAcc rowCost 1280 8832 (0,0) = (251723264284, 243719603260) :=
  @joinHigh rowCost 1280 128 8704 (0,0) (249926856584, 235999759397) (251723264284, 243719603260) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (251723264284, 243719603260) = (253594424068, 251742902692) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=144) (n:=16)
    (state:=(251723264284, 243719603260)) (result:=(253594424068, 251742902692)) (by decide) (by decide +kernel)

theorem throughHigh1152 : highAcc rowCost 1152 8960 (0,0) = (253594424068, 251742902692) :=
  @joinHigh rowCost 1152 128 8832 (0,0) (251723264284, 243719603260) (253594424068, 251742902692) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (253594424068, 251742902692) = (255535103910, 260091926368) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=128) (n:=16)
    (state:=(253594424068, 251742902692)) (result:=(255535103910, 260091926368)) (by decide) (by decide +kernel)

theorem throughHigh1024 : highAcc rowCost 1024 9088 (0,0) = (255535103910, 260091926368) :=
  @joinHigh rowCost 1024 128 8960 (0,0) (253594424068, 251742902692) (255535103910, 260091926368) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (255535103910, 260091926368) = (257540495331, 268791038659) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=112) (n:=16)
    (state:=(255535103910, 260091926368)) (result:=(257540495331, 268791038659)) (by decide) (by decide +kernel)

theorem throughHigh896 : highAcc rowCost 896 9216 (0,0) = (257540495331, 268791038659) :=
  @joinHigh rowCost 896 128 9088 (0,0) (255535103910, 260091926368) (257540495331, 268791038659) throughHigh1024 high896

end OppermannP2.HalfGreaves.MixedFamily.MixedRow51
