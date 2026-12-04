import OppermannP2.HalfGreavesSeventeenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (0, 0) = (127288875265, 1155654291) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 128 (0,0) = (127288875265, 1155654291) :=
  high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (127288875265, 1155654291) = (135113168714, 3083297254) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 256 (0,0) = (135113168714, 3083297254) :=
  @joinHigh rowCost 6016 128 128 (0,0) (127288875265, 1155654291) (135113168714, 3083297254) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (135113168714, 3083297254) = (148410341477, 5166210826) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 384 (0,0) = (148410341477, 5166210826) :=
  @joinHigh rowCost 5888 128 256 (0,0) (135113168714, 3083297254) (148410341477, 5166210826) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (148410341477, 5166210826) = (173358747942, 7529225983) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 512 (0,0) = (173358747942, 7529225983) :=
  @joinHigh rowCost 5760 128 384 (0,0) (148410341477, 5166210826) (173358747942, 7529225983) throughHigh5888 high5760

end OppermannP2.HalfGreaves.Reduced.Seventeenth
