import OppermannP2.HalfGreavesThirteenthHigh10

namespace OppermannP2.HalfGreaves.Reduced.Thirteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high0 : highAcc rowCost 0 128 (347335260568, 314385657342) = (351177254106, 329911964815) := by decide +kernel

theorem throughHigh0 : highAcc rowCost 0 5760 (0,0) = (351177254106, 329911964815) :=
  @joinHigh rowCost 0 128 5632 (0,0) (347335260568, 314385657342) (351177254106, 329911964815) throughHigh128 high0

end OppermannP2.HalfGreaves.Reduced.Thirteenth
