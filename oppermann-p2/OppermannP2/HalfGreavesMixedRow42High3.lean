import OppermannP2.HalfGreavesMixedRow42High2

namespace OppermannP2.HalfGreaves.MixedFamily.MixedRow42

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (228537531592, 89580230189) = (229828270334, 93433111196) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=592) (n:=16)
    (state:=(228537531592, 89580230189)) (result:=(229828270334, 93433111196)) (by decide) (by decide +kernel)

theorem throughHigh4736 : highAcc rowCost 4736 4736 (0,0) = (229828270334, 93433111196) :=
  @joinHigh rowCost 4736 128 4608 (0,0) (228537531592, 89580230189) (229828270334, 93433111196) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (229828270334, 93433111196) = (231114665335, 97373855978) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=576) (n:=16)
    (state:=(229828270334, 93433111196)) (result:=(231114665335, 97373855978)) (by decide) (by decide +kernel)

theorem throughHigh4608 : highAcc rowCost 4608 4864 (0,0) = (231114665335, 97373855978) :=
  @joinHigh rowCost 4608 128 4736 (0,0) (229828270334, 93433111196) (231114665335, 97373855978) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (231114665335, 97373855978) = (232365170819, 101405055648) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=560) (n:=16)
    (state:=(231114665335, 97373855978)) (result:=(232365170819, 101405055648)) (by decide) (by decide +kernel)

theorem throughHigh4480 : highAcc rowCost 4480 4992 (0,0) = (232365170819, 101405055648) :=
  @joinHigh rowCost 4480 128 4864 (0,0) (231114665335, 97373855978) (232365170819, 101405055648) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (232365170819, 101405055648) = (233582499375, 105529529440) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=544) (n:=16)
    (state:=(232365170819, 101405055648)) (result:=(233582499375, 105529529440)) (by decide) (by decide +kernel)

theorem throughHigh4352 : highAcc rowCost 4352 5120 (0,0) = (233582499375, 105529529440) :=
  @joinHigh rowCost 4352 128 4992 (0,0) (232365170819, 101405055648) (233582499375, 105529529440) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (233582499375, 105529529440) = (234790211314, 109750135829) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=528) (n:=16)
    (state:=(233582499375, 105529529440)) (result:=(234790211314, 109750135829)) (by decide) (by decide +kernel)

theorem throughHigh4224 : highAcc rowCost 4224 5248 (0,0) = (234790211314, 109750135829) :=
  @joinHigh rowCost 4224 128 5120 (0,0) (233582499375, 105529529440) (234790211314, 109750135829) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (234790211314, 109750135829) = (235958195566, 114069858892) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=512) (n:=16)
    (state:=(234790211314, 109750135829)) (result:=(235958195566, 114069858892)) (by decide) (by decide +kernel)

theorem throughHigh4096 : highAcc rowCost 4096 5376 (0,0) = (235958195566, 114069858892) :=
  @joinHigh rowCost 4096 128 5248 (0,0) (234790211314, 109750135829) (235958195566, 114069858892) throughHigh4224 high4096

set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (235958195566, 114069858892) = (237096751833, 118491976059) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=496) (n:=16)
    (state:=(235958195566, 114069858892)) (result:=(237096751833, 118491976059)) (by decide) (by decide +kernel)

theorem throughHigh3968 : highAcc rowCost 3968 5504 (0,0) = (237096751833, 118491976059) :=
  @joinHigh rowCost 3968 128 5376 (0,0) (235958195566, 114069858892) (237096751833, 118491976059) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (237096751833, 118491976059) = (238224680137, 123019821659) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=480) (n:=16)
    (state:=(237096751833, 118491976059)) (result:=(238224680137, 123019821659)) (by decide) (by decide +kernel)

theorem throughHigh3840 : highAcc rowCost 3840 5632 (0,0) = (238224680137, 123019821659) :=
  @joinHigh rowCost 3840 128 5504 (0,0) (237096751833, 118491976059) (238224680137, 123019821659) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (238224680137, 123019821659) = (239307190542, 127656973063) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=464) (n:=16)
    (state:=(238224680137, 123019821659)) (result:=(239307190542, 127656973063)) (by decide) (by decide +kernel)

theorem throughHigh3712 : highAcc rowCost 3712 5760 (0,0) = (239307190542, 127656973063) :=
  @joinHigh rowCost 3712 128 5632 (0,0) (238224680137, 123019821659) (239307190542, 127656973063) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (239307190542, 127656973063) = (240370335046, 132407306498) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=448) (n:=16)
    (state:=(239307190542, 127656973063)) (result:=(240370335046, 132407306498)) (by decide) (by decide +kernel)

theorem throughHigh3584 : highAcc rowCost 3584 5888 (0,0) = (240370335046, 132407306498) :=
  @joinHigh rowCost 3584 128 5760 (0,0) (239307190542, 127656973063) (240370335046, 132407306498) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (240370335046, 132407306498) = (241420809094, 137274808105) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=432) (n:=16)
    (state:=(240370335046, 132407306498)) (result:=(241420809094, 137274808105)) (by decide) (by decide +kernel)

theorem throughHigh3456 : highAcc rowCost 3456 6016 (0,0) = (241420809094, 137274808105) :=
  @joinHigh rowCost 3456 128 5888 (0,0) (240370335046, 132407306498) (241420809094, 137274808105) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (241420809094, 137274808105) = (242421929870, 142263800442) := 
  MixedPhysical.highAccWidth8_readout (r:=row) (bounds:=bounds) (a:=416) (n:=16)
    (state:=(241420809094, 137274808105)) (result:=(242421929870, 142263800442)) (by decide) (by decide +kernel)

theorem throughHigh3328 : highAcc rowCost 3328 6144 (0,0) = (242421929870, 142263800442) :=
  @joinHigh rowCost 3328 128 6016 (0,0) (241420809094, 137274808105) (242421929870, 142263800442) throughHigh3456 high3328

end OppermannP2.HalfGreaves.MixedFamily.MixedRow42
