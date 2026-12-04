import OppermannP2.HalfGreavesInitial44High3

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (425066686902, 152259680299) = (431347948199, 167835039847) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 2176 (0,0) = (431347948199, 167835039847) :=
  @joinHigh rowCost 640 128 2048 (0,0) (425066686902, 152259680299) (431347948199, 167835039847) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (431347948199, 167835039847) = (437070776281, 184225554430) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 2304 (0,0) = (437070776281, 184225554430) :=
  @joinHigh rowCost 512 128 2176 (0,0) (431347948199, 167835039847) (437070776281, 184225554430) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (437070776281, 184225554430) = (442336690399, 201474500058) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 2432 (0,0) = (442336690399, 201474500058) :=
  @joinHigh rowCost 384 128 2304 (0,0) (437070776281, 184225554430) (442336690399, 201474500058) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (442336690399, 201474500058) = (447080807140, 219632049217) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 2560 (0,0) = (447080807140, 219632049217) :=
  @joinHigh rowCost 256 128 2432 (0,0) (442336690399, 201474500058) (447080807140, 219632049217) throughHigh384 high256

end OppermannP2.HalfGreaves.Reduced.Initial44
