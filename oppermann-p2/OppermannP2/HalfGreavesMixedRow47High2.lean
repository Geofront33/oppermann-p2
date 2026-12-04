import OppermannP2.HalfGreavesMixedRow47High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow47

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (233216181949, 129059930402) = (234213181562, 133688833372) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=448) (n:=16)
    (state:=(233216181949, 129059930402)) (result:=(234213181562, 133688833372)) (by decide) (by decide +kernel)

theorem throughHigh3584 : highAcc rowCost 3584 6272 (0,0) = (234213181562, 133688833372) :=
  @joinHigh rowCost 3584 128 6144 (0,0) (233216181949, 129059930402) (234213181562, 133688833372) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (234213181562, 133688833372) = (235176115180, 138430969744) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=432) (n:=16)
    (state:=(234213181562, 133688833372)) (result:=(235176115180, 138430969744)) (by decide) (by decide +kernel)

theorem throughHigh3456 : highAcc rowCost 3456 6400 (0,0) = (235176115180, 138430969744) :=
  @joinHigh rowCost 3456 128 6272 (0,0) (234213181562, 133688833372) (235176115180, 138430969744) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (235176115180, 138430969744) = (236115954596, 143290569768) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=416) (n:=16)
    (state:=(235176115180, 138430969744)) (result:=(236115954596, 143290569768)) (by decide) (by decide +kernel)

theorem throughHigh3328 : highAcc rowCost 3328 6528 (0,0) = (236115954596, 143290569768) :=
  @joinHigh rowCost 3328 128 6400 (0,0) (235176115180, 138430969744) (236115954596, 143290569768) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (236115954596, 143290569768) = (237045058714, 148272043198) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=400) (n:=16)
    (state:=(236115954596, 143290569768)) (result:=(237045058714, 148272043198)) (by decide) (by decide +kernel)

theorem throughHigh3200 : highAcc rowCost 3200 6656 (0,0) = (237045058714, 148272043198) :=
  @joinHigh rowCost 3200 128 6528 (0,0) (236115954596, 143290569768) (237045058714, 148272043198) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (237045058714, 148272043198) = (237931602503, 153380148401) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=384) (n:=16)
    (state:=(237045058714, 148272043198)) (result:=(237931602503, 153380148401)) (by decide) (by decide +kernel)

theorem throughHigh3072 : highAcc rowCost 3072 6784 (0,0) = (237931602503, 153380148401) :=
  @joinHigh rowCost 3072 128 6656 (0,0) (237045058714, 148272043198) (237931602503, 153380148401) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (237931602503, 153380148401) = (238808695253, 158619998385) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=368) (n:=16)
    (state:=(237931602503, 153380148401)) (result:=(238808695253, 158619998385)) (by decide) (by decide +kernel)

theorem throughHigh2944 : highAcc rowCost 2944 6912 (0,0) = (238808695253, 158619998385) :=
  @joinHigh rowCost 2944 128 6784 (0,0) (237931602503, 153380148401) (238808695253, 158619998385) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (238808695253, 158619998385) = (239714692839, 163997382727) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=352) (n:=16)
    (state:=(238808695253, 158619998385)) (result:=(239714692839, 163997382727)) (by decide) (by decide +kernel)

theorem throughHigh2816 : highAcc rowCost 2816 7040 (0,0) = (239714692839, 163997382727) :=
  @joinHigh rowCost 2816 128 6912 (0,0) (238808695253, 158619998385) (239714692839, 163997382727) throughHigh2944 high2816

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (239714692839, 163997382727) = (240565507680, 169518404092) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=336) (n:=16)
    (state:=(239714692839, 163997382727)) (result:=(240565507680, 169518404092)) (by decide) (by decide +kernel)

theorem throughHigh2688 : highAcc rowCost 2688 7168 (0,0) = (240565507680, 169518404092) :=
  @joinHigh rowCost 2688 128 7040 (0,0) (239714692839, 163997382727) (240565507680, 169518404092) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (240565507680, 169518404092) = (241395953153, 175189556381) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=320) (n:=16)
    (state:=(240565507680, 169518404092)) (result:=(241395953153, 175189556381)) (by decide) (by decide +kernel)

theorem throughHigh2560 : highAcc rowCost 2560 7296 (0,0) = (241395953153, 175189556381) :=
  @joinHigh rowCost 2560 128 7168 (0,0) (240565507680, 169518404092) (241395953153, 175189556381) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (241395953153, 175189556381) = (242220652393, 181017569313) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=304) (n:=16)
    (state:=(241395953153, 175189556381)) (result:=(242220652393, 181017569313)) (by decide) (by decide +kernel)

theorem throughHigh2432 : highAcc rowCost 2432 7424 (0,0) = (242220652393, 181017569313) :=
  @joinHigh rowCost 2432 128 7296 (0,0) (241395953153, 175189556381) (242220652393, 181017569313) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (242220652393, 181017569313) = (243105149345, 187009949825) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=288) (n:=16)
    (state:=(242220652393, 181017569313)) (result:=(243105149345, 187009949825)) (by decide) (by decide +kernel)

theorem throughHigh2304 : highAcc rowCost 2304 7552 (0,0) = (243105149345, 187009949825) :=
  @joinHigh rowCost 2304 128 7424 (0,0) (242220652393, 181017569313) (243105149345, 187009949825) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (243105149345, 187009949825) = (244141783128, 193178491225) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=272) (n:=16)
    (state:=(243105149345, 187009949825)) (result:=(244141783128, 193178491225)) (by decide) (by decide +kernel)

theorem throughHigh2176 : highAcc rowCost 2176 7680 (0,0) = (244141783128, 193178491225) :=
  @joinHigh rowCost 2176 128 7552 (0,0) (243105149345, 187009949825) (244141783128, 193178491225) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (244141783128, 193178491225) = (245318706703, 199536138358) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=256) (n:=16)
    (state:=(244141783128, 193178491225)) (result:=(245318706703, 199536138358)) (by decide) (by decide +kernel)

theorem throughHigh2048 : highAcc rowCost 2048 7808 (0,0) = (245318706703, 199536138358) :=
  @joinHigh rowCost 2048 128 7680 (0,0) (244141783128, 193178491225) (245318706703, 199536138358) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (245318706703, 199536138358) = (246625501968, 206096578893) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=240) (n:=16)
    (state:=(245318706703, 199536138358)) (result:=(246625501968, 206096578893)) (by decide) (by decide +kernel)

theorem throughHigh1920 : highAcc rowCost 1920 7936 (0,0) = (246625501968, 206096578893) :=
  @joinHigh rowCost 1920 128 7808 (0,0) (245318706703, 199536138358) (246625501968, 206096578893) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (246625501968, 206096578893) = (248052532893, 212874349593) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=224) (n:=16)
    (state:=(246625501968, 206096578893)) (result:=(248052532893, 212874349593)) (by decide) (by decide +kernel)

theorem throughHigh1792 : highAcc rowCost 1792 8064 (0,0) = (248052532893, 212874349593) :=
  @joinHigh rowCost 1792 128 7936 (0,0) (246625501968, 206096578893) (248052532893, 212874349593) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (248052532893, 212874349593) = (249591037659, 219884958896) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=208) (n:=16)
    (state:=(248052532893, 212874349593)) (result:=(249591037659, 219884958896)) (by decide) (by decide +kernel)

theorem throughHigh1664 : highAcc rowCost 1664 8192 (0,0) = (249591037659, 219884958896) :=
  @joinHigh rowCost 1664 128 8064 (0,0) (248052532893, 212874349593) (249591037659, 219884958896) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (249591037659, 219884958896) = (251232988438, 227145020289) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=192) (n:=16)
    (state:=(249591037659, 219884958896)) (result:=(251232988438, 227145020289)) (by decide) (by decide +kernel)

theorem throughHigh1536 : highAcc rowCost 1536 8320 (0,0) = (251232988438, 227145020289) :=
  @joinHigh rowCost 1536 128 8192 (0,0) (249591037659, 219884958896) (251232988438, 227145020289) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (251232988438, 227145020289) = (252970996258, 234672405458) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=176) (n:=16)
    (state:=(251232988438, 227145020289)) (result:=(252970996258, 234672405458)) (by decide) (by decide +kernel)

theorem throughHigh1408 : highAcc rowCost 1408 8448 (0,0) = (252970996258, 234672405458) :=
  @joinHigh rowCost 1408 128 8320 (0,0) (251232988438, 227145020289) (252970996258, 234672405458) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (252970996258, 234672405458) = (254798276373, 242486419128) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=160) (n:=16)
    (state:=(252970996258, 234672405458)) (result:=(254798276373, 242486419128)) (by decide) (by decide +kernel)

theorem throughHigh1280 : highAcc rowCost 1280 8576 (0,0) = (254798276373, 242486419128) :=
  @joinHigh rowCost 1280 128 8448 (0,0) (252970996258, 234672405458) (254798276373, 242486419128) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (254798276373, 242486419128) = (256708434724, 250607995862) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=144) (n:=16)
    (state:=(254798276373, 242486419128)) (result:=(256708434724, 250607995862)) (by decide) (by decide +kernel)

theorem throughHigh1152 : highAcc rowCost 1152 8704 (0,0) = (256708434724, 250607995862) :=
  @joinHigh rowCost 1152 128 8576 (0,0) (254798276373, 242486419128) (256708434724, 250607995862) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (256708434724, 250607995862) = (258695553582, 259059928398) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=128) (n:=16)
    (state:=(256708434724, 250607995862)) (result:=(258695553582, 259059928398)) (by decide) (by decide +kernel)

theorem throughHigh1024 : highAcc rowCost 1024 8832 (0,0) = (258695553582, 259059928398) :=
  @joinHigh rowCost 1024 128 8704 (0,0) (256708434724, 250607995862) (258695553582, 259059928398) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (258695553582, 259059928398) = (260754171814, 267867135852) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=112) (n:=16)
    (state:=(258695553582, 259059928398)) (result:=(260754171814, 267867135852)) (by decide) (by decide +kernel)

theorem throughHigh896 : highAcc rowCost 896 8960 (0,0) = (260754171814, 267867135852) :=
  @joinHigh rowCost 896 128 8832 (0,0) (258695553582, 259059928398) (260754171814, 267867135852) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (260754171814, 267867135852) = (262879259727, 277056978039) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=96) (n:=16)
    (state:=(260754171814, 267867135852)) (result:=(262879259727, 277056978039)) (by decide) (by decide +kernel)

theorem throughHigh768 : highAcc rowCost 768 9088 (0,0) = (262879259727, 277056978039) :=
  @joinHigh rowCost 768 128 8960 (0,0) (260754171814, 267867135852) (262879259727, 277056978039) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (262879259727, 277056978039) = (265066209477, 286659626023) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=80) (n:=16)
    (state:=(262879259727, 277056978039)) (result:=(265066209477, 286659626023)) (by decide) (by decide +kernel)

theorem throughHigh640 : highAcc rowCost 640 9216 (0,0) = (265066209477, 286659626023) :=
  @joinHigh rowCost 640 128 9088 (0,0) (262879259727, 277056978039) (265066209477, 286659626023) throughHigh768 high640

end OppermannP2.HalfGreaves.MixedFamily.MixedRow47
