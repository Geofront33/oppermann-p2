import OppermannP2.HalfGreavesFifteenthHigh6

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (303395471394, 130487098487) = (305218419999, 138001901180) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 3712 (0,0) = (305218419999, 138001901180) :=
  @joinHigh rowCost 2304 128 3584 (0,0) (303395471394, 130487098487) (305218419999, 138001901180) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (305218419999, 138001901180) = (306961436559, 145752107769) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 3840 (0,0) = (306961436559, 145752107769) :=
  @joinHigh rowCost 2176 128 3712 (0,0) (305218419999, 138001901180) (306961436559, 145752107769) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (306961436559, 145752107769) = (308779674142, 153748536402) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 3968 (0,0) = (308779674142, 153748536402) :=
  @joinHigh rowCost 2048 128 3840 (0,0) (306961436559, 145752107769) (308779674142, 153748536402) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (308779674142, 153748536402) = (311487472015, 162017695040) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 4096 (0,0) = (311487472015, 162017695040) :=
  @joinHigh rowCost 1920 128 3968 (0,0) (308779674142, 153748536402) (311487472015, 162017695040) throughHigh2048 high1920

end OppermannP2.HalfGreaves.Reduced.Fifteenth
