import OppermannP2.HalfGreavesInitial47High3

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1024 : highAcc rowCost 1024 128 (397934770717, 130956311825) = (403815100441, 144102771506) := by decide +kernel

theorem throughHigh1024 : highAcc rowCost 1024 2176 (0,0) = (403815100441, 144102771506) :=
  @joinHigh rowCost 1024 128 2048 (0,0) (397934770717, 130956311825) (403815100441, 144102771506) throughHigh1152 high1024

set_option maxHeartbeats 0 in
private theorem high896 : highAcc rowCost 896 128 (403815100441, 144102771506) = (409172641624, 157886063763) := by decide +kernel

theorem throughHigh896 : highAcc rowCost 896 2304 (0,0) = (409172641624, 157886063763) :=
  @joinHigh rowCost 896 128 2176 (0,0) (403815100441, 144102771506) (409172641624, 157886063763) throughHigh1024 high896

set_option maxHeartbeats 0 in
private theorem high768 : highAcc rowCost 768 128 (409172641624, 157886063763) = (414102433565, 172333566097) := by decide +kernel

theorem throughHigh768 : highAcc rowCost 768 2432 (0,0) = (414102433565, 172333566097) :=
  @joinHigh rowCost 768 128 2304 (0,0) (409172641624, 157886063763) (414102433565, 172333566097) throughHigh896 high768

set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (414102433565, 172333566097) = (418543734344, 187476977526) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 2560 (0,0) = (418543734344, 187476977526) :=
  @joinHigh rowCost 640 128 2432 (0,0) (414102433565, 172333566097) (418543734344, 187476977526) throughHigh768 high640

end OppermannP2.HalfGreaves.Reduced.Initial47
