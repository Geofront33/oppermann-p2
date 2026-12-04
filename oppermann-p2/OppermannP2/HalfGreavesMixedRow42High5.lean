import OppermannP2.HalfGreavesMixedRow42High4

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (253017453638, 213669215627) = (253796328394, 220809180153) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=208) (n:=16)
    (state:=(253017453638, 213669215627)) (result:=(253796328394, 220809180153)) (by decide) (by decide +kernel)

theorem throughHigh1664 : highAcc rowCost 1664 7808 (0,0) = (253796328394, 220809180153) :=
  @joinHigh rowCost 1664 128 7680 (0,0) (253017453638, 213669215627) (253796328394, 220809180153) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (253796328394, 220809180153) = (254570417332, 228178388329) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=192) (n:=16)
    (state:=(253796328394, 220809180153)) (result:=(254570417332, 228178388329)) (by decide) (by decide +kernel)

theorem throughHigh1536 : highAcc rowCost 1536 7936 (0,0) = (254570417332, 228178388329) :=
  @joinHigh rowCost 1536 128 7808 (0,0) (253796328394, 220809180153) (254570417332, 228178388329) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (254570417332, 228178388329) = (255331771221, 235789993145) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=176) (n:=16)
    (state:=(254570417332, 228178388329)) (result:=(255331771221, 235789993145)) (by decide) (by decide +kernel)

theorem throughHigh1408 : highAcc rowCost 1408 8064 (0,0) = (255331771221, 235789993145) :=
  @joinHigh rowCost 1408 128 7936 (0,0) (254570417332, 228178388329) (255331771221, 235789993145) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (255331771221, 235789993145) = (256240324882, 243661663502) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=160) (n:=16)
    (state:=(255331771221, 235789993145)) (result:=(256240324882, 243661663502)) (by decide) (by decide +kernel)

theorem throughHigh1280 : highAcc rowCost 1280 8192 (0,0) = (256240324882, 243661663502) :=
  @joinHigh rowCost 1280 128 8064 (0,0) (255331771221, 235789993145) (256240324882, 243661663502) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (256240324882, 243661663502) = (257285227340, 251814431352) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=144) (n:=16)
    (state:=(256240324882, 243661663502)) (result:=(257285227340, 251814431352)) (by decide) (by decide +kernel)

theorem throughHigh1152 : highAcc rowCost 1152 8320 (0,0) = (257285227340, 251814431352) :=
  @joinHigh rowCost 1152 128 8192 (0,0) (256240324882, 243661663502) (257285227340, 251814431352) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (257285227340, 251814431352) = (258456460819, 260271039384) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=128) (n:=16)
    (state:=(257285227340, 251814431352)) (result:=(258456460819, 260271039384)) (by decide) (by decide +kernel)

theorem throughHigh1024 : highAcc rowCost 1024 8448 (0,0) = (258456460819, 260271039384) :=
  @joinHigh rowCost 1024 128 8320 (0,0) (257285227340, 251814431352) (258456460819, 260271039384) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (258456460819, 260271039384) = (259745028470, 269056221497) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=112) (n:=16)
    (state:=(258456460819, 260271039384)) (result:=(259745028470, 269056221497)) (by decide) (by decide +kernel)

theorem throughHigh896 : highAcc rowCost 896 8576 (0,0) = (259745028470, 269056221497) :=
  @joinHigh rowCost 896 128 8448 (0,0) (258456460819, 260271039384) (259745028470, 269056221497) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (259745028470, 269056221497) = (261142574209, 278197012105) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=96) (n:=16)
    (state:=(259745028470, 269056221497)) (result:=(261142574209, 278197012105)) (by decide) (by decide +kernel)

theorem throughHigh768 : highAcc rowCost 768 8704 (0,0) = (261142574209, 278197012105) :=
  @joinHigh rowCost 768 128 8576 (0,0) (259745028470, 269056221497) (261142574209, 278197012105) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (261142574209, 278197012105) = (262641490424, 287723106721) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=80) (n:=16)
    (state:=(261142574209, 278197012105)) (result:=(262641490424, 287723106721)) (by decide) (by decide +kernel)

theorem throughHigh640 : highAcc rowCost 640 8832 (0,0) = (262641490424, 287723106721) :=
  @joinHigh rowCost 640 128 8704 (0,0) (261142574209, 278197012105) (262641490424, 287723106721) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (262641490424, 287723106721) = (264234647536, 297667286016) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=64) (n:=16)
    (state:=(262641490424, 287723106721)) (result:=(264234647536, 297667286016)) (by decide) (by decide +kernel)

theorem throughHigh512 : highAcc rowCost 512 8960 (0,0) = (264234647536, 297667286016) :=
  @joinHigh rowCost 512 128 8832 (0,0) (262641490424, 287723106721) (264234647536, 297667286016) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (264234647536, 297667286016) = (265915468982, 308065921443) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=48) (n:=16)
    (state:=(264234647536, 297667286016)) (result:=(265915468982, 308065921443)) (by decide) (by decide +kernel)

theorem throughHigh384 : highAcc rowCost 384 9088 (0,0) = (265915468982, 308065921443) :=
  @joinHigh rowCost 384 128 8960 (0,0) (264234647536, 297667286016) (265915468982, 308065921443) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (265915468982, 308065921443) = (271577489943, 319073305501) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=32) (n:=16)
    (state:=(265915468982, 308065921443)) (result:=(271577489943, 319073305501)) (by decide) (by decide +kernel)

theorem throughHigh256 : highAcc rowCost 256 9216 (0,0) = (271577489943, 319073305501) :=
  @joinHigh rowCost 256 128 9088 (0,0) (265915468982, 308065921443) (271577489943, 319073305501) throughHigh384 high256

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
