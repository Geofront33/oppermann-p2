import OppermannP2.HalfGreavesMixedRow46High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow46

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3520 : highAcc rowCost 3520 128 (234400020436, 130682645590) = (235402080961, 135381576586) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=440) (n:=16)
    (state:=(234400020436, 130682645590)) (result:=(235402080961, 135381576586)) (by decide) (by decide +kernel)

theorem throughHigh3520 : highAcc rowCost 3520 6272 (0,0) = (235402080961, 135381576586) :=
  @joinHigh rowCost 3520 128 6144 (0,0) (234400020436, 130682645590) (235402080961, 135381576586) throughHigh3648 high3520

set_option maxHeartbeats 0 in
private theorem high3392 : highAcc rowCost 3392 128 (235402080961, 135381576586) = (236369902566, 140196427073) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=424) (n:=16)
    (state:=(235402080961, 135381576586)) (result:=(236369902566, 140196427073)) (by decide) (by decide +kernel)

theorem throughHigh3392 : highAcc rowCost 3392 6400 (0,0) = (236369902566, 140196427073) :=
  @joinHigh rowCost 3392 128 6272 (0,0) (235402080961, 135381576586) (236369902566, 140196427073) throughHigh3520 high3392

set_option maxHeartbeats 0 in
private theorem high3264 : highAcc rowCost 3264 128 (236369902566, 140196427073) = (237314512742, 145131581065) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=408) (n:=16)
    (state:=(236369902566, 140196427073)) (result:=(237314512742, 145131581065)) (by decide) (by decide +kernel)

theorem throughHigh3264 : highAcc rowCost 3264 6528 (0,0) = (237314512742, 145131581065) :=
  @joinHigh rowCost 3264 128 6400 (0,0) (236369902566, 140196427073) (237314512742, 145131581065) throughHigh3392 high3264

set_option maxHeartbeats 0 in
private theorem high3136 : highAcc rowCost 3136 128 (237314512742, 145131581065) = (238248333124, 150191613365) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=392) (n:=16)
    (state:=(237314512742, 145131581065)) (result:=(238248333124, 150191613365)) (by decide) (by decide +kernel)

theorem throughHigh3136 : highAcc rowCost 3136 6656 (0,0) = (238248333124, 150191613365) :=
  @joinHigh rowCost 3136 128 6528 (0,0) (237314512742, 145131581065) (238248333124, 150191613365) throughHigh3264 high3136

set_option maxHeartbeats 0 in
private theorem high3008 : highAcc rowCost 3008 128 (238248333124, 150191613365) = (239139377135, 155381462255) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=376) (n:=16)
    (state:=(238248333124, 150191613365)) (result:=(239139377135, 155381462255)) (by decide) (by decide +kernel)

theorem throughHigh3008 : highAcc rowCost 3008 6784 (0,0) = (239139377135, 155381462255) :=
  @joinHigh rowCost 3008 128 6656 (0,0) (238248333124, 150191613365) (239139377135, 155381462255) throughHigh3136 high3008

set_option maxHeartbeats 0 in
private theorem high2880 : highAcc rowCost 2880 128 (239139377135, 155381462255) = (240020922132, 160706436826) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=360) (n:=16)
    (state:=(239139377135, 155381462255)) (result:=(240020922132, 160706436826)) (by decide) (by decide +kernel)

theorem throughHigh2880 : highAcc rowCost 2880 6912 (0,0) = (240020922132, 160706436826) :=
  @joinHigh rowCost 2880 128 6784 (0,0) (239139377135, 155381462255) (240020922132, 160706436826) throughHigh3008 high2880

set_option maxHeartbeats 0 in
private theorem high2752 : highAcc rowCost 2752 128 (240020922132, 160706436826) = (240931518691, 166172545520) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=344) (n:=16)
    (state:=(240020922132, 160706436826)) (result:=(240931518691, 166172545520)) (by decide) (by decide +kernel)

theorem throughHigh2752 : highAcc rowCost 2752 7040 (0,0) = (240931518691, 166172545520) :=
  @joinHigh rowCost 2752 128 6912 (0,0) (240020922132, 160706436826) (240931518691, 166172545520) throughHigh2880 high2752

set_option maxHeartbeats 0 in
private theorem high2624 : highAcc rowCost 2624 128 (240931518691, 166172545520) = (241786652389, 171786128269) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=328) (n:=16)
    (state:=(240931518691, 166172545520)) (result:=(241786652389, 171786128269)) (by decide) (by decide +kernel)

theorem throughHigh2624 : highAcc rowCost 2624 7168 (0,0) = (241786652389, 171786128269) :=
  @joinHigh rowCost 2624 128 7040 (0,0) (240931518691, 166172545520) (241786652389, 171786128269) throughHigh2752 high2624

set_option maxHeartbeats 0 in
private theorem high2496 : highAcc rowCost 2496 128 (241786652389, 171786128269) = (242621313321, 177553937703) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=312) (n:=16)
    (state:=(241786652389, 171786128269)) (result:=(242621313321, 177553937703)) (by decide) (by decide +kernel)

theorem throughHigh2496 : highAcc rowCost 2496 7296 (0,0) = (242621313321, 177553937703) :=
  @joinHigh rowCost 2496 128 7168 (0,0) (241786652389, 171786128269) (242621313321, 177553937703) throughHigh2624 high2496

set_option maxHeartbeats 0 in
private theorem high2368 : highAcc rowCost 2368 128 (242621313321, 177553937703) = (243577512644, 183483920173) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=296) (n:=16)
    (state:=(242621313321, 177553937703)) (result:=(243577512644, 183483920173)) (by decide) (by decide +kernel)

theorem throughHigh2368 : highAcc rowCost 2368 7424 (0,0) = (243577512644, 183483920173) :=
  @joinHigh rowCost 2368 128 7296 (0,0) (242621313321, 177553937703) (243577512644, 183483920173) throughHigh2496 high2368

set_option maxHeartbeats 0 in
private theorem high2240 : highAcc rowCost 2240 128 (243577512644, 183483920173) = (244689220000, 189588138780) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=280) (n:=16)
    (state:=(243577512644, 183483920173)) (result:=(244689220000, 189588138780)) (by decide) (by decide +kernel)

theorem throughHigh2240 : highAcc rowCost 2240 7552 (0,0) = (244689220000, 189588138780) :=
  @joinHigh rowCost 2240 128 7424 (0,0) (243577512644, 183483920173) (244689220000, 189588138780) throughHigh2368 high2240

set_option maxHeartbeats 0 in
private theorem high2112 : highAcc rowCost 2112 128 (244689220000, 189588138780) = (245944118056, 195879354584) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=264) (n:=16)
    (state:=(244689220000, 189588138780)) (result:=(245944118056, 195879354584)) (by decide) (by decide +kernel)

theorem throughHigh2112 : highAcc rowCost 2112 7680 (0,0) = (245944118056, 195879354584) :=
  @joinHigh rowCost 2112 128 7552 (0,0) (244689220000, 189588138780) (245944118056, 195879354584) throughHigh2240 high2112

set_option maxHeartbeats 0 in
private theorem high1984 : highAcc rowCost 1984 128 (245944118056, 195879354584) = (247331540851, 202371036780) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=248) (n:=16)
    (state:=(245944118056, 195879354584)) (result:=(247331540851, 202371036780)) (by decide) (by decide +kernel)

theorem throughHigh1984 : highAcc rowCost 1984 7808 (0,0) = (247331540851, 202371036780) :=
  @joinHigh rowCost 1984 128 7680 (0,0) (245944118056, 195879354584) (247331540851, 202371036780) throughHigh2112 high1984

set_option maxHeartbeats 0 in
private theorem high1856 : highAcc rowCost 1856 128 (247331540851, 202371036780) = (248841483376, 209077465923) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=232) (n:=16)
    (state:=(247331540851, 202371036780)) (result:=(248841483376, 209077465923)) (by decide) (by decide +kernel)

theorem throughHigh1856 : highAcc rowCost 1856 7936 (0,0) = (248841483376, 209077465923) :=
  @joinHigh rowCost 1856 128 7808 (0,0) (247331540851, 202371036780) (248841483376, 209077465923) throughHigh1984 high1856

set_option maxHeartbeats 0 in
private theorem high1728 : highAcc rowCost 1728 128 (248841483376, 209077465923) = (250464964429, 216013851601) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=216) (n:=16)
    (state:=(248841483376, 209077465923)) (result:=(250464964429, 216013851601)) (by decide) (by decide +kernel)

theorem throughHigh1728 : highAcc rowCost 1728 8064 (0,0) = (250464964429, 216013851601) :=
  @joinHigh rowCost 1728 128 7936 (0,0) (248841483376, 209077465923) (250464964429, 216013851601) throughHigh1856 high1728

set_option maxHeartbeats 0 in
private theorem high1600 : highAcc rowCost 1600 128 (250464964429, 216013851601) = (252193663852, 223196459446) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=200) (n:=16)
    (state:=(250464964429, 216013851601)) (result:=(252193663852, 223196459446)) (by decide) (by decide +kernel)

theorem throughHigh1600 : highAcc rowCost 1600 8192 (0,0) = (252193663852, 223196459446) :=
  @joinHigh rowCost 1600 128 8064 (0,0) (250464964429, 216013851601) (252193663852, 223196459446) throughHigh1728 high1600

set_option maxHeartbeats 0 in
private theorem high1472 : highAcc rowCost 1472 128 (252193663852, 223196459446) = (254020018766, 230642757989) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=184) (n:=16)
    (state:=(252193663852, 223196459446)) (result:=(254020018766, 230642757989)) (by decide) (by decide +kernel)

theorem throughHigh1472 : highAcc rowCost 1472 8320 (0,0) = (254020018766, 230642757989) :=
  @joinHigh rowCost 1472 128 8192 (0,0) (252193663852, 223196459446) (254020018766, 230642757989) throughHigh1600 high1472

set_option maxHeartbeats 0 in
private theorem high1344 : highAcc rowCost 1344 128 (254020018766, 230642757989) = (255937042820, 238371583701) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=168) (n:=16)
    (state:=(254020018766, 230642757989)) (result:=(255937042820, 238371583701)) (by decide) (by decide +kernel)

theorem throughHigh1344 : highAcc rowCost 1344 8448 (0,0) = (255937042820, 238371583701) :=
  @joinHigh rowCost 1344 128 8320 (0,0) (254020018766, 230642757989) (255937042820, 238371583701) throughHigh1472 high1344

set_option maxHeartbeats 0 in
private theorem high1216 : highAcc rowCost 1216 128 (255937042820, 238371583701) = (257938199603, 246403329175) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=152) (n:=16)
    (state:=(255937042820, 238371583701)) (result:=(257938199603, 246403329175)) (by decide) (by decide +kernel)

theorem throughHigh1216 : highAcc rowCost 1216 8576 (0,0) = (257938199603, 246403329175) :=
  @joinHigh rowCost 1216 128 8448 (0,0) (255937042820, 238371583701) (257938199603, 246403329175) throughHigh1344 high1216

set_option maxHeartbeats 0 in
private theorem high1088 : highAcc rowCost 1088 128 (257938199603, 246403329175) = (260017416640, 254760157223) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=136) (n:=16)
    (state:=(257938199603, 246403329175)) (result:=(260017416640, 254760157223)) (by decide) (by decide +kernel)

theorem throughHigh1088 : highAcc rowCost 1088 8704 (0,0) = (260017416640, 254760157223) :=
  @joinHigh rowCost 1088 128 8576 (0,0) (257938199603, 246403329175) (260017416640, 254760157223) throughHigh1216 high1088

set_option maxHeartbeats 0 in
private theorem high960 : highAcc rowCost 960 128 (260017416640, 254760157223) = (262169052560, 263466253169) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=120) (n:=16)
    (state:=(260017416640, 254760157223)) (result:=(262169052560, 263466253169)) (by decide) (by decide +kernel)

theorem throughHigh960 : highAcc rowCost 960 8832 (0,0) = (262169052560, 263466253169) :=
  @joinHigh rowCost 960 128 8704 (0,0) (260017416640, 254760157223) (262169052560, 263466253169) throughHigh1088 high960

set_option maxHeartbeats 0 in
private theorem high832 : highAcc rowCost 832 128 (262169052560, 263466253169) = (264387964780, 272548119937) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=104) (n:=16)
    (state:=(262169052560, 263466253169)) (result:=(264387964780, 272548119937)) (by decide) (by decide +kernel)

theorem throughHigh832 : highAcc rowCost 832 8960 (0,0) = (264387964780, 272548119937) :=
  @joinHigh rowCost 832 128 8832 (0,0) (262169052560, 263466253169) (264387964780, 272548119937) throughHigh960 high832

set_option maxHeartbeats 0 in
private theorem high704 : highAcc rowCost 704 128 (264387964780, 272548119937) = (266669393361, 282034924559) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=88) (n:=16)
    (state:=(264387964780, 272548119937)) (result:=(266669393361, 282034924559)) (by decide) (by decide +kernel)

theorem throughHigh704 : highAcc rowCost 704 9088 (0,0) = (266669393361, 282034924559) :=
  @joinHigh rowCost 704 128 8960 (0,0) (264387964780, 272548119937) (266669393361, 282034924559) throughHigh832 high704

set_option maxHeartbeats 0 in
private theorem high576 : highAcc rowCost 576 128 (266669393361, 282034924559) = (269008994211, 291958908695) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=72) (n:=16)
    (state:=(266669393361, 282034924559)) (result:=(269008994211, 291958908695)) (by decide) (by decide +kernel)

theorem throughHigh576 : highAcc rowCost 576 9216 (0,0) = (269008994211, 291958908695) :=
  @joinHigh rowCost 576 128 9088 (0,0) (266669393361, 282034924559) (269008994211, 291958908695) throughHigh704 high576

end OppermannP2.HalfGreaves.MixedFamily.MixedRow46
