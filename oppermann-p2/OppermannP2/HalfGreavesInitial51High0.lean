import OppermannP2.HalfGreavesInitial51Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial51

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high3584 : highAcc rowCost 3584 128 (0, 0) = (177206081250, 2247681306) := by decide +kernel

theorem throughHigh3584 : highAcc rowCost 3584 128 (0,0) = (177206081250, 2247681306) :=
  high3584

set_option maxHeartbeats 0 in
private theorem high3456 : highAcc rowCost 3456 128 (177206081250, 2247681306) = (188098725072, 6015760158) := by decide +kernel

theorem throughHigh3456 : highAcc rowCost 3456 256 (0,0) = (188098725072, 6015760158) :=
  @joinHigh rowCost 3456 128 128 (0,0) (177206081250, 2247681306) (188098725072, 6015760158) throughHigh3584 high3456

set_option maxHeartbeats 0 in
private theorem high3328 : highAcc rowCost 3328 128 (188098725072, 6015760158) = (206610475389, 10111632295) := by decide +kernel

theorem throughHigh3328 : highAcc rowCost 3328 384 (0,0) = (206610475389, 10111632295) :=
  @joinHigh rowCost 3328 128 256 (0,0) (188098725072, 6015760158) (206610475389, 10111632295) throughHigh3456 high3328

set_option maxHeartbeats 0 in
private theorem high3200 : highAcc rowCost 3200 128 (206610475389, 10111632295) = (241342570664, 14787038681) := by decide +kernel

theorem throughHigh3200 : highAcc rowCost 3200 512 (0,0) = (241342570664, 14787038681) :=
  @joinHigh rowCost 3200 128 384 (0,0) (206610475389, 10111632295) (241342570664, 14787038681) throughHigh3328 high3200

end OppermannP2.HalfGreaves.Reduced.Initial51
