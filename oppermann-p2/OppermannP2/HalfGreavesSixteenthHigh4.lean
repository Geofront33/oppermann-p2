import OppermannP2.HalfGreavesSixteenthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3968 : highAcc rowCost 3968 128 (267184774624, 54296408003) = (271132996011, 59327902008) := by decide +kernel

theorem throughHigh3968 : highAcc rowCost 3968 2176 (0,0) = (271132996011, 59327902008) :=
  @joinHigh rowCost 3968 128 2048 (0,0) (267184774624, 54296408003) (271132996011, 59327902008) throughHigh4096 high3968

set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (271132996011, 59327902008) = (274730202234, 64527320056) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 2304 (0,0) = (274730202234, 64527320056) :=
  @joinHigh rowCost 3840 128 2176 (0,0) (271132996011, 59327902008) (274730202234, 64527320056) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (274730202234, 64527320056) = (278040205394, 69894743445) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 2432 (0,0) = (278040205394, 69894743445) :=
  @joinHigh rowCost 3712 128 2304 (0,0) (274730202234, 64527320056) (278040205394, 69894743445) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (278040205394, 69894743445) = (281022221631, 75430751329) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 2560 (0,0) = (281022221631, 75430751329) :=
  @joinHigh rowCost 3584 128 2432 (0,0) (278040205394, 69894743445) (281022221631, 75430751329) throughHigh3712 high3584

end OppermannP2.HalfGreaves.Reduced.Sixteenth
