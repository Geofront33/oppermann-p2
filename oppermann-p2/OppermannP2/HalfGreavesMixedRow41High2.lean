import OppermannP2.HalfGreavesMixedRow41High1

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow41

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (214404844243, 50449218269) = (215998581984, 53502783842) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=768) (n:=16)
    (state:=(214404844243, 50449218269)) (result:=(215998581984, 53502783842)) (by decide) (by decide +kernel)

theorem throughHigh6144 : highAcc rowCost 6144 3200 (0,0) = (215998581984, 53502783842) :=
  @joinHigh rowCost 6144 128 3072 (0,0) (214404844243, 50449218269) (215998581984, 53502783842) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (215998581984, 53502783842) = (217519488067, 56622635755) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=752) (n:=16)
    (state:=(215998581984, 53502783842)) (result:=(217519488067, 56622635755)) (by decide) (by decide +kernel)

theorem throughHigh6016 : highAcc rowCost 6016 3328 (0,0) = (217519488067, 56622635755) :=
  @joinHigh rowCost 6016 128 3200 (0,0) (215998581984, 53502783842) (217519488067, 56622635755) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (217519488067, 56622635755) = (218972876685, 59809776789) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=736) (n:=16)
    (state:=(217519488067, 56622635755)) (result:=(218972876685, 59809776789)) (by decide) (by decide +kernel)

theorem throughHigh5888 : highAcc rowCost 5888 3456 (0,0) = (218972876685, 59809776789) :=
  @joinHigh rowCost 5888 128 3328 (0,0) (217519488067, 56622635755) (218972876685, 59809776789) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (218972876685, 59809776789) = (220360921328, 63065086682) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=720) (n:=16)
    (state:=(218972876685, 59809776789)) (result:=(220360921328, 63065086682)) (by decide) (by decide +kernel)

theorem throughHigh5760 : highAcc rowCost 5760 3584 (0,0) = (220360921328, 63065086682) :=
  @joinHigh rowCost 5760 128 3456 (0,0) (218972876685, 59809776789) (220360921328, 63065086682) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (220360921328, 63065086682) = (221684957684, 66389735023) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=704) (n:=16)
    (state:=(220360921328, 63065086682)) (result:=(221684957684, 66389735023)) (by decide) (by decide +kernel)

theorem throughHigh5632 : highAcc rowCost 5632 3712 (0,0) = (221684957684, 66389735023) :=
  @joinHigh rowCost 5632 128 3584 (0,0) (220360921328, 63065086682) (221684957684, 66389735023) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (221684957684, 66389735023) = (222950938132, 69784871461) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=688) (n:=16)
    (state:=(221684957684, 66389735023)) (result:=(222950938132, 69784871461)) (by decide) (by decide +kernel)

theorem throughHigh5504 : highAcc rowCost 5504 3840 (0,0) = (222950938132, 69784871461) :=
  @joinHigh rowCost 5504 128 3712 (0,0) (221684957684, 66389735023) (222950938132, 69784871461) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (222950938132, 69784871461) = (224213080016, 73252039866) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=672) (n:=16)
    (state:=(222950938132, 69784871461)) (result:=(224213080016, 73252039866)) (by decide) (by decide +kernel)

theorem throughHigh5376 : highAcc rowCost 5376 3968 (0,0) = (224213080016, 73252039866) :=
  @joinHigh rowCost 5376 128 3840 (0,0) (222950938132, 69784871461) (224213080016, 73252039866) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (224213080016, 73252039866) = (225568160870, 76794440149) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=656) (n:=16)
    (state:=(224213080016, 73252039866)) (result:=(225568160870, 76794440149)) (by decide) (by decide +kernel)

theorem throughHigh5248 : highAcc rowCost 5248 4096 (0,0) = (225568160870, 76794440149) :=
  @joinHigh rowCost 5248 128 3968 (0,0) (224213080016, 73252039866) (225568160870, 76794440149) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (225568160870, 76794440149) = (226899290100, 80415000449) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=640) (n:=16)
    (state:=(225568160870, 76794440149)) (result:=(226899290100, 80415000449)) (by decide) (by decide +kernel)

theorem throughHigh5120 : highAcc rowCost 5120 4224 (0,0) = (226899290100, 80415000449) :=
  @joinHigh rowCost 5120 128 4096 (0,0) (225568160870, 76794440149) (226899290100, 80415000449) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (226899290100, 80415000449) = (228251631824, 84116527601) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=624) (n:=16)
    (state:=(226899290100, 80415000449)) (result:=(228251631824, 84116527601)) (by decide) (by decide +kernel)

theorem throughHigh4992 : highAcc rowCost 4992 4352 (0,0) = (228251631824, 84116527601) :=
  @joinHigh rowCost 4992 128 4224 (0,0) (226899290100, 80415000449) (228251631824, 84116527601) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (228251631824, 84116527601) = (229614129201, 87901606033) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=608) (n:=16)
    (state:=(228251631824, 84116527601)) (result:=(229614129201, 87901606033)) (by decide) (by decide +kernel)

theorem throughHigh4864 : highAcc rowCost 4864 4480 (0,0) = (229614129201, 87901606033) :=
  @joinHigh rowCost 4864 128 4352 (0,0) (228251631824, 84116527601) (229614129201, 87901606033) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (229614129201, 87901606033) = (230943189820, 91772783313) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=592) (n:=16)
    (state:=(229614129201, 87901606033)) (result:=(230943189820, 91772783313)) (by decide) (by decide +kernel)

theorem throughHigh4736 : highAcc rowCost 4736 4608 (0,0) = (230943189820, 91772783313) :=
  @joinHigh rowCost 4736 128 4480 (0,0) (229614129201, 87901606033) (230943189820, 91772783313) throughHigh4864 high4736

end OppermannP2.HalfGreaves.MixedFamily.MixedRow41
