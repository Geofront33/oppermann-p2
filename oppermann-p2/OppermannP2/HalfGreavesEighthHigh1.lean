import OppermannP2.HalfGreavesEighthHigh0

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (198523727481, 9922035328) = (212984887228, 13579070508) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 640 (0,0) = (212984887228, 13579070508) :=
  @joinHigh rowCost 4480 128 512 (0,0) (198523727481, 9922035328) (212984887228, 13579070508) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (212984887228, 13579070508) = (229959643954, 17495261119) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 768 (0,0) = (229959643954, 17495261119) :=
  @joinHigh rowCost 4352 128 640 (0,0) (212984887228, 13579070508) (229959643954, 17495261119) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (229959643954, 17495261119) = (238202434886, 21682821584) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 896 (0,0) = (238202434886, 21682821584) :=
  @joinHigh rowCost 4224 128 768 (0,0) (229959643954, 17495261119) (238202434886, 21682821584) throughHigh4352 high4224

set_option maxHeartbeats 0 in
private theorem high4096 : highAcc rowCost 4096 128 (238202434886, 21682821584) = (249557328360, 26166210911) := by decide +kernel

theorem throughHigh4096 : highAcc rowCost 4096 1024 (0,0) = (249557328360, 26166210911) :=
  @joinHigh rowCost 4096 128 896 (0,0) (238202434886, 21682821584) (249557328360, 26166210911) throughHigh4224 high4096

end OppermannP2.HalfGreaves.Reduced.Eighth
