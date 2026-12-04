import OppermannP2.HalfGreavesRow38High10

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (248582274926, 136452921449) = (249711851001, 141699228933) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 5760 (0,0) = (249711851001, 141699228933) :=
  @joinHigh rowCost 3200 128 5632 (0,0) (248582274926, 136452921449) (249711851001, 141699228933) throughHigh3328 high3200

set_option maxHeartbeats 0 in
private theorem high3072 : highAcc rowCost 3072 128 (249711851001, 141699228933) = (250821219178, 147082566785) := by decide +kernel

theorem throughHigh3072 : highAcc rowCost 3072 5888 (0,0) = (250821219178, 147082566785) :=
  @joinHigh rowCost 3072 128 5760 (0,0) (249711851001, 141699228933) (250821219178, 147082566785) throughHigh3200 high3072

set_option maxHeartbeats 0 in
private theorem high2944 : highAcc rowCost 2944 128 (250821219178, 147082566785) = (251917366011, 152608292394) := by decide +kernel

theorem throughHigh2944 : highAcc rowCost 2944 6016 (0,0) = (251917366011, 152608292394) :=
  @joinHigh rowCost 2944 128 5888 (0,0) (250821219178, 147082566785) (251917366011, 152608292394) throughHigh3072 high2944

set_option maxHeartbeats 0 in
private theorem high2816 : highAcc rowCost 2816 128 (251917366011, 152608292394) = (252962013777, 158282226490) := by decide +kernel

theorem throughHigh2816 : highAcc rowCost 2816 6144 (0,0) = (252962013777, 158282226490) :=
  @joinHigh rowCost 2816 128 6016 (0,0) (251917366011, 152608292394) (252962013777, 158282226490) throughHigh2944 high2816

end OppermannP2.HalfGreaves.MixedPhysical.Row38
