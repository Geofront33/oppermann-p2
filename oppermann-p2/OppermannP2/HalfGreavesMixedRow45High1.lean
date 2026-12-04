import OppermannP2.HalfGreavesMixedRow45High0

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow45

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (204367606422, 45275420862) = (206012213808, 48068125153) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=816) (n:=16)
    (state:=(204367606422, 45275420862)) (result:=(206012213808, 48068125153)) (by decide) (by decide +kernel)

theorem throughHigh6528 : highAcc rowCost 6528 3200 (0,0) = (206012213808, 48068125153) :=
  @joinHigh rowCost 6528 128 3072 (0,0) (204367606422, 45275420862) (206012213808, 48068125153) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (206012213808, 48068125153) = (207586797996, 50921506819) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=800) (n:=16)
    (state:=(206012213808, 48068125153)) (result:=(207586797996, 50921506819)) (by decide) (by decide +kernel)

theorem throughHigh6400 : highAcc rowCost 6400 3328 (0,0) = (207586797996, 50921506819) :=
  @joinHigh rowCost 6400 128 3200 (0,0) (206012213808, 48068125153) (207586797996, 50921506819) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (207586797996, 50921506819) = (209077787442, 53836193775) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=784) (n:=16)
    (state:=(207586797996, 50921506819)) (result:=(209077787442, 53836193775)) (by decide) (by decide +kernel)

theorem throughHigh6272 : highAcc rowCost 6272 3456 (0,0) = (209077787442, 53836193775) :=
  @joinHigh rowCost 6272 128 3328 (0,0) (207586797996, 50921506819) (209077787442, 53836193775) throughHigh6400 high6272

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (209077787442, 53836193775) = (210505521706, 56812916812) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=768) (n:=16)
    (state:=(209077787442, 53836193775)) (result:=(210505521706, 56812916812)) (by decide) (by decide +kernel)

theorem throughHigh6144 : highAcc rowCost 6144 3584 (0,0) = (210505521706, 56812916812) :=
  @joinHigh rowCost 6144 128 3456 (0,0) (209077787442, 53836193775) (210505521706, 56812916812) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (210505521706, 56812916812) = (211865891663, 59852498758) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=752) (n:=16)
    (state:=(210505521706, 56812916812)) (result:=(211865891663, 59852498758)) (by decide) (by decide +kernel)

theorem throughHigh6016 : highAcc rowCost 6016 3712 (0,0) = (211865891663, 59852498758) :=
  @joinHigh rowCost 6016 128 3584 (0,0) (210505521706, 56812916812) (211865891663, 59852498758) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (211865891663, 59852498758) = (213162422342, 62955838345) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=736) (n:=16)
    (state:=(211865891663, 59852498758)) (result:=(213162422342, 62955838345)) (by decide) (by decide +kernel)

theorem throughHigh5888 : highAcc rowCost 5888 3840 (0,0) = (213162422342, 62955838345) :=
  @joinHigh rowCost 5888 128 3712 (0,0) (211865891663, 59852498758) (213162422342, 62955838345) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (213162422342, 62955838345) = (214541702746, 66124882031) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=720) (n:=16)
    (state:=(213162422342, 62955838345)) (result:=(214541702746, 66124882031)) (by decide) (by decide +kernel)

theorem throughHigh5760 : highAcc rowCost 5760 3968 (0,0) = (214541702746, 66124882031) :=
  @joinHigh rowCost 5760 128 3840 (0,0) (213162422342, 62955838345) (214541702746, 66124882031) throughHigh5888 high5760

set_option maxHeartbeats 0 in
private theorem high5632 : highAcc rowCost 5632 128 (214541702746, 66124882031) = (215934166350, 69362344192) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=704) (n:=16)
    (state:=(214541702746, 66124882031)) (result:=(215934166350, 69362344192)) (by decide) (by decide +kernel)

theorem throughHigh5632 : highAcc rowCost 5632 4096 (0,0) = (215934166350, 69362344192) :=
  @joinHigh rowCost 5632 128 3968 (0,0) (214541702746, 66124882031) (215934166350, 69362344192) throughHigh5760 high5632

set_option maxHeartbeats 0 in
private theorem high5504 : highAcc rowCost 5504 128 (215934166350, 69362344192) = (217322600287, 72670595721) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=688) (n:=16)
    (state:=(215934166350, 69362344192)) (result:=(217322600287, 72670595721)) (by decide) (by decide +kernel)

theorem throughHigh5504 : highAcc rowCost 5504 4224 (0,0) = (217322600287, 72670595721) :=
  @joinHigh rowCost 5504 128 4096 (0,0) (215934166350, 69362344192) (217322600287, 72670595721) throughHigh5632 high5504

set_option maxHeartbeats 0 in
private theorem high5376 : highAcc rowCost 5376 128 (217322600287, 72670595721) = (218720242344, 76051831562) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=672) (n:=16)
    (state:=(217322600287, 72670595721)) (result:=(218720242344, 76051831562)) (by decide) (by decide +kernel)

theorem throughHigh5376 : highAcc rowCost 5376 4352 (0,0) = (218720242344, 76051831562) :=
  @joinHigh rowCost 5376 128 4224 (0,0) (217322600287, 72670595721) (218720242344, 76051831562) throughHigh5504 high5376

set_option maxHeartbeats 0 in
private theorem high5248 : highAcc rowCost 5248 128 (218720242344, 76051831562) = (220116150029, 79508116724) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=656) (n:=16)
    (state:=(218720242344, 76051831562)) (result:=(220116150029, 79508116724)) (by decide) (by decide +kernel)

theorem throughHigh5248 : highAcc rowCost 5248 4480 (0,0) = (220116150029, 79508116724) :=
  @joinHigh rowCost 5248 128 4352 (0,0) (218720242344, 76051831562) (220116150029, 79508116724) throughHigh5376 high5248

set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (220116150029, 79508116724) = (221455772014, 83041568450) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=640) (n:=16)
    (state:=(220116150029, 79508116724)) (result:=(221455772014, 83041568450)) (by decide) (by decide +kernel)

theorem throughHigh5120 : highAcc rowCost 5120 4608 (0,0) = (221455772014, 83041568450) :=
  @joinHigh rowCost 5120 128 4480 (0,0) (220116150029, 79508116724) (221455772014, 83041568450) throughHigh5248 high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (221455772014, 83041568450) = (222787885520, 86654363764) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=624) (n:=16)
    (state:=(221455772014, 83041568450)) (result:=(222787885520, 86654363764)) (by decide) (by decide +kernel)

theorem throughHigh4992 : highAcc rowCost 4992 4736 (0,0) = (222787885520, 86654363764) :=
  @joinHigh rowCost 4992 128 4608 (0,0) (221455772014, 83041568450) (222787885520, 86654363764) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (222787885520, 86654363764) = (224109257960, 90348653666) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=608) (n:=16)
    (state:=(222787885520, 86654363764)) (result:=(224109257960, 90348653666)) (by decide) (by decide +kernel)

theorem throughHigh4864 : highAcc rowCost 4864 4864 (0,0) = (224109257960, 90348653666) :=
  @joinHigh rowCost 4864 128 4736 (0,0) (222787885520, 86654363764) (224109257960, 90348653666) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (224109257960, 90348653666) = (225374991259, 94126706072) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=592) (n:=16)
    (state:=(224109257960, 90348653666)) (result:=(225374991259, 94126706072)) (by decide) (by decide +kernel)

theorem throughHigh4736 : highAcc rowCost 4736 4992 (0,0) = (225374991259, 94126706072) :=
  @joinHigh rowCost 4736 128 4864 (0,0) (224109257960, 90348653666) (225374991259, 94126706072) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (225374991259, 94126706072) = (226623069865, 97990961324) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=576) (n:=16)
    (state:=(225374991259, 94126706072)) (result:=(226623069865, 97990961324)) (by decide) (by decide +kernel)

theorem throughHigh4608 : highAcc rowCost 4608 5120 (0,0) = (226623069865, 97990961324) :=
  @joinHigh rowCost 4608 128 4992 (0,0) (225374991259, 94126706072) (226623069865, 97990961324) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (226623069865, 97990961324) = (227857381469, 101943855132) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=560) (n:=16)
    (state:=(226623069865, 97990961324)) (result:=(227857381469, 101943855132)) (by decide) (by decide +kernel)

theorem throughHigh4480 : highAcc rowCost 4480 5248 (0,0) = (227857381469, 101943855132) :=
  @joinHigh rowCost 4480 128 5120 (0,0) (226623069865, 97990961324) (227857381469, 101943855132) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (227857381469, 101943855132) = (229036116675, 105988015616) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=544) (n:=16)
    (state:=(227857381469, 101943855132)) (result:=(229036116675, 105988015616)) (by decide) (by decide +kernel)

theorem throughHigh4352 : highAcc rowCost 4352 5376 (0,0) = (229036116675, 105988015616) :=
  @joinHigh rowCost 4352 128 5248 (0,0) (227857381469, 101943855132) (229036116675, 105988015616) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (229036116675, 105988015616) = (230198599375, 110126258451) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=528) (n:=16)
    (state:=(229036116675, 105988015616)) (result:=(230198599375, 110126258451)) (by decide) (by decide +kernel)

theorem throughHigh4224 : highAcc rowCost 4224 5504 (0,0) = (230198599375, 110126258451) :=
  @joinHigh rowCost 4224 128 5376 (0,0) (229036116675, 105988015616) (230198599375, 110126258451) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (230198599375, 110126258451) = (231343873244, 114361456092) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=512) (n:=16)
    (state:=(230198599375, 110126258451)) (result:=(231343873244, 114361456092)) (by decide) (by decide +kernel)

theorem throughHigh4096 : highAcc rowCost 4096 5632 (0,0) = (231343873244, 114361456092) :=
  @joinHigh rowCost 4096 128 5504 (0,0) (230198599375, 110126258451) (231343873244, 114361456092) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (231343873244, 114361456092) = (232438732298, 118696736568) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=496) (n:=16)
    (state:=(231343873244, 114361456092)) (result:=(232438732298, 118696736568)) (by decide) (by decide +kernel)

theorem throughHigh3968 : highAcc rowCost 3968 5760 (0,0) = (232438732298, 118696736568) :=
  @joinHigh rowCost 3968 128 5632 (0,0) (231343873244, 114361456092) (232438732298, 118696736568) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (232438732298, 118696736568) = (233520959070, 123135415630) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=480) (n:=16)
    (state:=(232438732298, 118696736568)) (result:=(233520959070, 123135415630)) (by decide) (by decide +kernel)

theorem throughHigh3840 : highAcc rowCost 3840 5888 (0,0) = (233520959070, 123135415630) :=
  @joinHigh rowCost 3840 128 5760 (0,0) (232438732298, 118696736568) (233520959070, 123135415630) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (233520959070, 123135415630) = (234577013866, 127680920567) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=464) (n:=16)
    (state:=(233520959070, 123135415630)) (result:=(234577013866, 127680920567)) (by decide) (by decide +kernel)

theorem throughHigh3712 : highAcc rowCost 3712 6016 (0,0) = (234577013866, 127680920567) :=
  @joinHigh rowCost 3712 128 5888 (0,0) (233520959070, 123135415630) (234577013866, 127680920567) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (234577013866, 127680920567) = (235595938908, 132337013682) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=448) (n:=16)
    (state:=(234577013866, 127680920567)) (result:=(235595938908, 132337013682)) (by decide) (by decide +kernel)

theorem throughHigh3584 : highAcc rowCost 3584 6144 (0,0) = (235595938908, 132337013682) :=
  @joinHigh rowCost 3584 128 6016 (0,0) (234577013866, 127680920567) (235595938908, 132337013682) throughHigh3712 high3584

end OppermannP2.HalfGreaves.MixedFamily.MixedRow45
