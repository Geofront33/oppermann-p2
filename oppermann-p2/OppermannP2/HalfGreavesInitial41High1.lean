import OppermannP2.HalfGreavesInitial41High0

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (300206612289, 23148794099) = (322074707515, 31861764267) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 640 (0,0) = (322074707515, 31861764267) :=
  @joinHigh rowCost 1792 128 512 (0,0) (300206612289, 23148794099) (322074707515, 31861764267) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (322074707515, 31861764267) = (347743851833, 41288514552) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 768 (0,0) = (347743851833, 41288514552) :=
  @joinHigh rowCost 1664 128 640 (0,0) (322074707515, 31861764267) (347743851833, 41288514552) throughHigh1792 high1664

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (347743851833, 41288514552) = (360208560071, 51476644201) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 896 (0,0) = (360208560071, 51476644201) :=
  @joinHigh rowCost 1536 128 768 (0,0) (347743851833, 41288514552) (360208560071, 51476644201) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (360208560071, 51476644201) = (377379374593, 62507809917) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 1024 (0,0) = (377379374593, 62507809917) :=
  @joinHigh rowCost 1408 128 896 (0,0) (360208560071, 51476644201) (377379374593, 62507809917) throughHigh1536 high1408

end OppermannP2.HalfGreaves.Reduced.Initial41
