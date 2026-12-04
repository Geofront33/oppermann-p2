import OppermannP2.HalfGreavesSeventhData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (0, 0) = (148155903996, 1567919940) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 128 (0,0) = (148155903996, 1567919940) :=
  high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (148155903996, 1567919940) = (157262868503, 4188716472) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 256 (0,0) = (157262868503, 4188716472) :=
  @joinHigh rowCost 4736 128 128 (0,0) (148155903996, 1567919940) (157262868503, 4188716472) throughHigh4864 high4736

set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (157262868503, 4188716472) = (172739905653, 7027615595) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 384 (0,0) = (172739905653, 7027615595) :=
  @joinHigh rowCost 4608 128 256 (0,0) (157262868503, 4188716472) (172739905653, 7027615595) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (172739905653, 7027615595) = (201778214817, 10256504669) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 512 (0,0) = (201778214817, 10256504669) :=
  @joinHigh rowCost 4480 128 384 (0,0) (172739905653, 7027615595) (201778214817, 10256504669) throughHigh4608 high4480

end OppermannP2.HalfGreaves.Reduced.Seventh
