import OppermannP2.HalfGreavesMixedRow42High3

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (242421929870, 142263800442) = (243413579410, 147378910052) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=400) (n:=16)
    (state:=(242421929870, 142263800442)) (result:=(243413579410, 147378910052)) (by decide) (by decide +kernel)

theorem throughHigh3200 : highAcc rowCost 3200 6272 (0,0) = (243413579410, 147378910052) :=
  @joinHigh rowCost 3200 128 6144 (0,0) (242421929870, 142263800442) (243413579410, 147378910052) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (243413579410, 147378910052) = (244381585374, 152624977244) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=384) (n:=16)
    (state:=(243413579410, 147378910052)) (result:=(244381585374, 152624977244)) (by decide) (by decide +kernel)

theorem throughHigh3072 : highAcc rowCost 3072 6400 (0,0) = (244381585374, 152624977244) :=
  @joinHigh rowCost 3072 128 6272 (0,0) (243413579410, 147378910052) (244381585374, 152624977244) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (244381585374, 152624977244) = (245316513723, 158007301199) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=368) (n:=16)
    (state:=(244381585374, 152624977244)) (result:=(245316513723, 158007301199)) (by decide) (by decide +kernel)

theorem throughHigh2944 : highAcc rowCost 2944 6528 (0,0) = (245316513723, 158007301199) :=
  @joinHigh rowCost 2944 128 6400 (0,0) (244381585374, 152624977244) (245316513723, 158007301199) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (245316513723, 158007301199) = (246242393348, 163531469116) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=352) (n:=16)
    (state:=(245316513723, 158007301199)) (result:=(246242393348, 163531469116)) (by decide) (by decide +kernel)

theorem throughHigh2816 : highAcc rowCost 2816 6656 (0,0) = (246242393348, 163531469116) :=
  @joinHigh rowCost 2816 128 6528 (0,0) (245316513723, 158007301199) (246242393348, 163531469116) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (246242393348, 163531469116) = (247133889664, 169203456923) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=336) (n:=16)
    (state:=(246242393348, 163531469116)) (result:=(247133889664, 169203456923)) (by decide) (by decide +kernel)

theorem throughHigh2688 : highAcc rowCost 2688 6784 (0,0) = (247133889664, 169203456923) :=
  @joinHigh rowCost 2688 128 6656 (0,0) (246242393348, 163531469116) (247133889664, 169203456923) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (247133889664, 169203456923) = (248007899769, 175029773983) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=320) (n:=16)
    (state:=(247133889664, 169203456923)) (result:=(248007899769, 175029773983)) (by decide) (by decide +kernel)

theorem throughHigh2560 : highAcc rowCost 2560 6912 (0,0) = (248007899769, 175029773983) :=
  @joinHigh rowCost 2560 128 6784 (0,0) (247133889664, 169203456923) (248007899769, 175029773983) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (248007899769, 175029773983) = (248869109020, 181017286047) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=304) (n:=16)
    (state:=(248007899769, 175029773983)) (result:=(248869109020, 181017286047)) (by decide) (by decide +kernel)

theorem throughHigh2432 : highAcc rowCost 2432 7040 (0,0) = (248869109020, 181017286047) :=
  @joinHigh rowCost 2432 128 6912 (0,0) (248007899769, 175029773983) (248869109020, 181017286047) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (248869109020, 181017286047) = (249735144098, 187174401088) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=288) (n:=16)
    (state:=(248869109020, 181017286047)) (result:=(249735144098, 187174401088)) (by decide) (by decide +kernel)

theorem throughHigh2304 : highAcc rowCost 2304 7168 (0,0) = (249735144098, 187174401088) :=
  @joinHigh rowCost 2304 128 7040 (0,0) (248869109020, 181017286047) (249735144098, 187174401088) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (249735144098, 187174401088) = (250595410247, 193509043224) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=272) (n:=16)
    (state:=(249735144098, 187174401088)) (result:=(250595410247, 193509043224)) (by decide) (by decide +kernel)

theorem throughHigh2176 : highAcc rowCost 2176 7296 (0,0) = (250595410247, 193509043224) :=
  @joinHigh rowCost 2176 128 7168 (0,0) (249735144098, 187174401088) (250595410247, 193509043224) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (250595410247, 193509043224) = (251447646433, 200029876089) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=256) (n:=16)
    (state:=(250595410247, 193509043224)) (result:=(251447646433, 200029876089)) (by decide) (by decide +kernel)

theorem throughHigh2048 : highAcc rowCost 2048 7424 (0,0) = (251447646433, 200029876089) :=
  @joinHigh rowCost 2048 128 7296 (0,0) (250595410247, 193509043224) (251447646433, 200029876089) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (251447646433, 200029876089) = (252234354847, 206746466217) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=240) (n:=16)
    (state:=(251447646433, 200029876089)) (result:=(252234354847, 206746466217)) (by decide) (by decide +kernel)

theorem throughHigh1920 : highAcc rowCost 1920 7552 (0,0) = (252234354847, 206746466217) :=
  @joinHigh rowCost 1920 128 7424 (0,0) (251447646433, 200029876089) (252234354847, 206746466217) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (252234354847, 206746466217) = (253017453638, 213669215627) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=224) (n:=16)
    (state:=(252234354847, 206746466217)) (result:=(253017453638, 213669215627)) (by decide) (by decide +kernel)

theorem throughHigh1792 : highAcc rowCost 1792 7680 (0,0) = (253017453638, 213669215627) :=
  @joinHigh rowCost 1792 128 7552 (0,0) (252234354847, 206746466217) (253017453638, 213669215627) throughHigh1920 high1792

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
