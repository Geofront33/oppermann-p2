import OppermannP2.HalfGreavesFifthHigh5

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (347994723838, 147461402058) = (351538312667, 157598705015) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 3200 (0,0) = (351538312667, 157598705015) :=
  @joinHigh rowCost 1536 128 3072 (0,0) (347994723838, 147461402058) (351538312667, 157598705015) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (351538312667, 157598705015) = (356240239751, 168168083844) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 3328 (0,0) = (356240239751, 168168083844) :=
  @joinHigh rowCost 1408 128 3200 (0,0) (351538312667, 157598705015) (356240239751, 168168083844) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (356240239751, 168168083844) = (359147330002, 179171780091) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 3456 (0,0) = (359147330002, 179171780091) :=
  @joinHigh rowCost 1280 128 3328 (0,0) (356240239751, 168168083844) (359147330002, 179171780091) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (359147330002, 179171780091) = (363617257833, 190641584434) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 3584 (0,0) = (363617257833, 190641584434) :=
  @joinHigh rowCost 1152 128 3456 (0,0) (359147330002, 179171780091) (363617257833, 190641584434) throughHigh1280 high1152

end OppermannP2.HalfGreaves.Reduced.Fifth
