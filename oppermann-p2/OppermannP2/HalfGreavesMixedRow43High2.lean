import OppermannP2.HalfGreavesMixedRow43High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow43

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (209984125805, 48210844701) = (211545002974, 51118942896) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=800) (n:=16)
    (state:=(209984125805, 48210844701)) (result:=(211545002974, 51118942896)) (by decide) (by decide +kernel)

theorem throughHigh6400 : highAcc rowCost 6400 3200 (0,0) = (211545002974, 51118942896) :=
  @joinHigh rowCost 6400 128 3072 (0,0) (209984125805, 48210844701) (211545002974, 51118942896) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (211545002974, 51118942896) = (213034550169, 54088990543) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=784) (n:=16)
    (state:=(211545002974, 51118942896)) (result:=(213034550169, 54088990543)) (by decide) (by decide +kernel)

theorem throughHigh6272 : highAcc rowCost 6272 3328 (0,0) = (213034550169, 54088990543) :=
  @joinHigh rowCost 6272 128 3200 (0,0) (211545002974, 51118942896) (213034550169, 54088990543) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (213034550169, 54088990543) = (214457972011, 57121857606) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=768) (n:=16)
    (state:=(213034550169, 54088990543)) (result:=(214457972011, 57121857606)) (by decide) (by decide +kernel)

theorem throughHigh6144 : highAcc rowCost 6144 3456 (0,0) = (214457972011, 57121857606) :=
  @joinHigh rowCost 6144 128 3328 (0,0) (213034550169, 54088990543) (214457972011, 57121857606) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (214457972011, 57121857606) = (215817397177, 60218292169) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=752) (n:=16)
    (state:=(214457972011, 57121857606)) (result:=(215817397177, 60218292169)) (by decide) (by decide +kernel)

theorem throughHigh6016 : highAcc rowCost 6016 3584 (0,0) = (215817397177, 60218292169) :=
  @joinHigh rowCost 6016 128 3456 (0,0) (214457972011, 57121857606) (215817397177, 60218292169) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (215817397177, 60218292169) = (217114133814, 63379312943) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=736) (n:=16)
    (state:=(215817397177, 60218292169)) (result:=(217114133814, 63379312943)) (by decide) (by decide +kernel)

theorem throughHigh5888 : highAcc rowCost 5888 3712 (0,0) = (217114133814, 63379312943) :=
  @joinHigh rowCost 5888 128 3584 (0,0) (215817397177, 60218292169) (217114133814, 63379312943) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (217114133814, 63379312943) = (218354011573, 66605914041) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=720) (n:=16)
    (state:=(217114133814, 63379312943)) (result:=(218354011573, 66605914041)) (by decide) (by decide +kernel)

theorem throughHigh5760 : highAcc rowCost 5760 3840 (0,0) = (218354011573, 66605914041) :=
  @joinHigh rowCost 5760 128 3712 (0,0) (217114133814, 63379312943) (218354011573, 66605914041) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (218354011573, 66605914041) = (219590129912, 69899458086) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=704) (n:=16)
    (state:=(218354011573, 66605914041)) (result:=(219590129912, 69899458086)) (by decide) (by decide +kernel)

theorem throughHigh5632 : highAcc rowCost 5632 3968 (0,0) = (219590129912, 69899458086) :=
  @joinHigh rowCost 5632 128 3840 (0,0) (218354011573, 66605914041) (219590129912, 69899458086) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (219590129912, 69899458086) = (220917270955, 73262873201) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=688) (n:=16)
    (state:=(219590129912, 69899458086)) (result:=(220917270955, 73262873201)) (by decide) (by decide +kernel)

theorem throughHigh5504 : highAcc rowCost 5504 4096 (0,0) = (220917270955, 73262873201) :=
  @joinHigh rowCost 5504 128 3968 (0,0) (219590129912, 69899458086) (220917270955, 73262873201) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (220917270955, 73262873201) = (222220954222, 76698820111) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=672) (n:=16)
    (state:=(220917270955, 73262873201)) (result:=(222220954222, 76698820111)) (by decide) (by decide +kernel)

theorem throughHigh5376 : highAcc rowCost 5376 4224 (0,0) = (222220954222, 76698820111) :=
  @joinHigh rowCost 5376 128 4096 (0,0) (220917270955, 73262873201) (222220954222, 76698820111) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (222220954222, 76698820111) = (223545412611, 80209834667) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=656) (n:=16)
    (state:=(222220954222, 76698820111)) (result:=(223545412611, 80209834667)) (by decide) (by decide +kernel)

theorem throughHigh5248 : highAcc rowCost 5248 4352 (0,0) = (223545412611, 80209834667) :=
  @joinHigh rowCost 5248 128 4224 (0,0) (222220954222, 76698820111) (223545412611, 80209834667) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (223545412611, 80209834667) = (224879817259, 83798231624) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=640) (n:=16)
    (state:=(223545412611, 80209834667)) (result:=(224879817259, 83798231624)) (by decide) (by decide +kernel)

theorem throughHigh5120 : highAcc rowCost 5120 4480 (0,0) = (224879817259, 83798231624) :=
  @joinHigh rowCost 5120 128 4352 (0,0) (223545412611, 80209834667) (224879817259, 83798231624) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (224879817259, 83798231624) = (226181474566, 87466280259) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=624) (n:=16)
    (state:=(224879817259, 83798231624)) (result:=(226181474566, 87466280259)) (by decide) (by decide +kernel)

theorem throughHigh4992 : highAcc rowCost 4992 4608 (0,0) = (226181474566, 87466280259) :=
  @joinHigh rowCost 4992 128 4480 (0,0) (224879817259, 83798231624) (226181474566, 87466280259) throughHigh5120 high4992

end OppermannP2.HalfGreaves.MixedFamily.MixedRow43
