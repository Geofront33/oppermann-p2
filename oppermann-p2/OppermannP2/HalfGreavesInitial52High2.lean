import OppermannP2.HalfGreavesInitial52High1

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (297549122275, 37800633496) = (305319476437, 44716368306) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 1152 (0,0) = (305319476437, 44716368306) :=
  @joinHigh rowCost 2688 128 1024 (0,0) (297549122275, 37800633496) (305319476437, 44716368306) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (305319476437, 44716368306) = (312889902415, 51982022027) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 1280 (0,0) = (312889902415, 51982022027) :=
  @joinHigh rowCost 2560 128 1152 (0,0) (305319476437, 44716368306) (312889902415, 51982022027) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (312889902415, 51982022027) = (323028693491, 59637565600) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 1408 (0,0) = (323028693491, 59637565600) :=
  @joinHigh rowCost 2432 128 1280 (0,0) (312889902415, 51982022027) (323028693491, 59637565600) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (323028693491, 59637565600) = (331952932062, 67720019663) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 1536 (0,0) = (331952932062, 67720019663) :=
  @joinHigh rowCost 2304 128 1408 (0,0) (323028693491, 59637565600) (331952932062, 67720019663) throughHigh2432 high2304

end OppermannP2.HalfGreaves.Reduced.Initial52
