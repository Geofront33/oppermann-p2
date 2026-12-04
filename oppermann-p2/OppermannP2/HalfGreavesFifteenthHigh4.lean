import OppermannP2.HalfGreavesFifteenthHigh3

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3840 : highAcc rowCost 3840 128 (271057017735, 56012072331) = (275062459721, 61213728821) := by decide +kernel

theorem throughHigh3840 : highAcc rowCost 3840 2176 (0,0) = (275062459721, 61213728821) :=
  @joinHigh rowCost 3840 128 2048 (0,0) (271057017735, 56012072331) (275062459721, 61213728821) throughHigh3968 high3840

set_option maxHeartbeats 0 in
private theorem high3712 : highAcc rowCost 3712 128 (275062459721, 61213728821) = (278711799368, 66590939840) := by decide +kernel

theorem throughHigh3712 : highAcc rowCost 3712 2304 (0,0) = (278711799368, 66590939840) :=
  @joinHigh rowCost 3712 128 2176 (0,0) (275062459721, 61213728821) (278711799368, 66590939840) throughHigh3840 high3712

set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (278711799368, 66590939840) = (282069773588, 72143995430) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 2432 (0,0) = (282069773588, 72143995430) :=
  @joinHigh rowCost 3584 128 2304 (0,0) (278711799368, 66590939840) (282069773588, 72143995430) throughHigh3712 high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (282069773588, 72143995430) = (285095007452, 77873713343) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 2560 (0,0) = (285095007452, 77873713343) :=
  @joinHigh rowCost 3456 128 2432 (0,0) (282069773588, 72143995430) (285095007452, 77873713343) throughHigh3584 high3456

end OppermannP2.HalfGreaves.Reduced.Fifteenth
