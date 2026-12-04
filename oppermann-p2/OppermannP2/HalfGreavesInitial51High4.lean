import OppermannP2.HalfGreavesInitial51High3

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (366724200464, 108910726556) = (372143327858, 119620992439) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 2176 (0,0) = (372143327858, 119620992439) :=
  @joinHigh rowCost 1536 128 2048 (0,0) (366724200464, 108910726556) (372143327858, 119620992439) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (372143327858, 119620992439) = (377080669732, 130806088313) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 2304 (0,0) = (377080669732, 130806088313) :=
  @joinHigh rowCost 1408 128 2176 (0,0) (372143327858, 119620992439) (377080669732, 130806088313) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (377080669732, 130806088313) = (381623811325, 142481237489) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 2432 (0,0) = (381623811325, 142481237489) :=
  @joinHigh rowCost 1280 128 2304 (0,0) (377080669732, 130806088313) (381623811325, 142481237489) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (381623811325, 142481237489) = (385716774788, 154664189733) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 2560 (0,0) = (385716774788, 154664189733) :=
  @joinHigh rowCost 1152 128 2432 (0,0) (381623811325, 142481237489) (385716774788, 154664189733) throughHigh1280 high1152

end OppermannP2.HalfGreaves.Reduced.Initial51
