import OppermannP2.HalfGreavesMixedRow39High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow39

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (219015701108, 52847981884) = (220643712779, 56058297243) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=736) (n:=16)
    (state:=(219015701108, 52847981884)) (result:=(220643712779, 56058297243)) (by decide) (by decide +kernel)

theorem throughHigh5888 : highAcc rowCost 5888 3200 (0,0) = (220643712779, 56058297243) :=
  @joinHigh rowCost 5888 128 3072 (0,0) (219015701108, 52847981884) (220643712779, 56058297243) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (220643712779, 56058297243) = (222197326520, 59339680435) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=720) (n:=16)
    (state:=(220643712779, 56058297243)) (result:=(222197326520, 59339680435)) (by decide) (by decide +kernel)

theorem throughHigh5760 : highAcc rowCost 5760 3328 (0,0) = (222197326520, 59339680435) :=
  @joinHigh rowCost 5760 128 3200 (0,0) (220643712779, 56058297243) (222197326520, 59339680435) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (222197326520, 59339680435) = (223681970808, 62693287569) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=704) (n:=16)
    (state:=(222197326520, 59339680435)) (result:=(223681970808, 62693287569)) (by decide) (by decide +kernel)

theorem throughHigh5632 : highAcc rowCost 5632 3456 (0,0) = (223681970808, 62693287569) :=
  @joinHigh rowCost 5632 128 3328 (0,0) (222197326520, 59339680435) (223681970808, 62693287569) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (223681970808, 62693287569) = (225099865873, 66120151254) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=688) (n:=16)
    (state:=(223681970808, 62693287569)) (result:=(225099865873, 66120151254)) (by decide) (by decide +kernel)

theorem throughHigh5504 : highAcc rowCost 5504 3584 (0,0) = (225099865873, 66120151254) :=
  @joinHigh rowCost 5504 128 3456 (0,0) (223681970808, 62693287569) (225099865873, 66120151254) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (225099865873, 66120151254) = (226452376128, 69621615608) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=672) (n:=16)
    (state:=(225099865873, 66120151254)) (result:=(226452376128, 69621615608)) (by decide) (by decide +kernel)

theorem throughHigh5376 : highAcc rowCost 5376 3712 (0,0) = (226452376128, 69621615608) :=
  @joinHigh rowCost 5376 128 3584 (0,0) (225099865873, 66120151254) (226452376128, 69621615608) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (226452376128, 69621615608) = (227745581963, 73199010785) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=656) (n:=16)
    (state:=(226452376128, 69621615608)) (result:=(227745581963, 73199010785)) (by decide) (by decide +kernel)

theorem throughHigh5248 : highAcc rowCost 5248 3840 (0,0) = (227745581963, 73199010785) :=
  @joinHigh rowCost 5248 128 3712 (0,0) (226452376128, 69621615608) (227745581963, 73199010785) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (227745581963, 73199010785) = (229034866682, 76854090057) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=640) (n:=16)
    (state:=(227745581963, 73199010785)) (result:=(229034866682, 76854090057)) (by decide) (by decide +kernel)

theorem throughHigh5120 : highAcc rowCost 5120 3968 (0,0) = (229034866682, 76854090057) :=
  @joinHigh rowCost 5120 128 3840 (0,0) (227745581963, 73199010785) (229034866682, 76854090057) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (229034866682, 76854090057) = (230419089060, 80590361944) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=624) (n:=16)
    (state:=(229034866682, 76854090057)) (result:=(230419089060, 80590361944)) (by decide) (by decide +kernel)

theorem throughHigh4992 : highAcc rowCost 4992 4096 (0,0) = (230419089060, 80590361944) :=
  @joinHigh rowCost 4992 128 3968 (0,0) (229034866682, 76854090057) (230419089060, 80590361944) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (230419089060, 80590361944) = (231778844726, 84411060005) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=608) (n:=16)
    (state:=(230419089060, 80590361944)) (result:=(231778844726, 84411060005)) (by decide) (by decide +kernel)

theorem throughHigh4864 : highAcc rowCost 4864 4224 (0,0) = (231778844726, 84411060005) :=
  @joinHigh rowCost 4864 128 4096 (0,0) (230419089060, 80590361944) (231778844726, 84411060005) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (231778844726, 84411060005) = (233160269068, 88319301973) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=592) (n:=16)
    (state:=(231778844726, 84411060005)) (result:=(233160269068, 88319301973)) (by decide) (by decide +kernel)

theorem throughHigh4736 : highAcc rowCost 4736 4352 (0,0) = (233160269068, 88319301973) :=
  @joinHigh rowCost 4736 128 4224 (0,0) (231778844726, 84411060005) (233160269068, 88319301973) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (233160269068, 88319301973) = (234552067463, 92317983495) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=576) (n:=16)
    (state:=(233160269068, 88319301973)) (result:=(234552067463, 92317983495)) (by decide) (by decide +kernel)

theorem throughHigh4608 : highAcc rowCost 4608 4480 (0,0) = (234552067463, 92317983495) :=
  @joinHigh rowCost 4608 128 4352 (0,0) (233160269068, 88319301973) (234552067463, 92317983495) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (234552067463, 92317983495) = (235909710031, 96409974546) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=560) (n:=16)
    (state:=(234552067463, 92317983495)) (result:=(235909710031, 96409974546)) (by decide) (by decide +kernel)

theorem throughHigh4480 : highAcc rowCost 4480 4608 (0,0) = (235909710031, 96409974546) :=
  @joinHigh rowCost 4480 128 4480 (0,0) (234552067463, 92317983495) (235909710031, 96409974546) throughHigh4608 high4480

end OppermannP2.HalfGreaves.MixedFamily.MixedRow39
