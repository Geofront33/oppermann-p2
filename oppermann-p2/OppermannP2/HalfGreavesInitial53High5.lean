import OppermannP2.HalfGreavesInitial53High4

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (371161424796, 141437590750) = (374801608811, 152916325629) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 2688 (0,0) = (374801608811, 152916325629) :=
  @joinHigh rowCost 1280 128 2560 (0,0) (371161424796, 141437590750) (374801608811, 152916325629) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (374801608811, 152916325629) = (378146591911, 164870556237) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 2816 (0,0) = (378146591911, 164870556237) :=
  @joinHigh rowCost 1152 128 2688 (0,0) (374801608811, 152916325629) (378146591911, 164870556237) throughHigh1280 high1152

set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (378146591911, 164870556237) = (382736089226, 177339214695) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 2944 (0,0) = (382736089226, 177339214695) :=
  @joinHigh rowCost 1024 128 2816 (0,0) (378146591911, 164870556237) (382736089226, 177339214695) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (382736089226, 177339214695) = (387390352952, 190408358496) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 3072 (0,0) = (387390352952, 190408358496) :=
  @joinHigh rowCost 896 128 2944 (0,0) (382736089226, 177339214695) (387390352952, 190408358496) throughHigh1024 high896

end OppermannP2.HalfGreaves.Reduced.Initial53
