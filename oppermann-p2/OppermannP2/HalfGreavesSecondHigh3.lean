import OppermannP2.HalfGreavesSecondHigh2

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc secondCost 2688 128 (308242008343, 57721708239) = (315515786711, 64891334611) := by decide +kernel
theorem throughHigh2688 : highAcc secondCost 2688 1664 (0,0) = (315515786711, 64891334611) :=
  @joinHigh secondCost 2688 128 1536 (0,0) (308242008343, 57721708239) (315515786711, 64891334611) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc secondCost 2560 128 (315515786711, 64891334611) = (322537982266, 72401247425) := by decide +kernel
theorem throughHigh2560 : highAcc secondCost 2560 1792 (0,0) = (322537982266, 72401247425) :=
  @joinHigh secondCost 2560 128 1664 (0,0) (315515786711, 64891334611) (322537982266, 72401247425) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc secondCost 2432 128 (322537982266, 72401247425) = (328471348358, 80244678936) := by decide +kernel
theorem throughHigh2432 : highAcc secondCost 2432 1920 (0,0) = (328471348358, 80244678936) :=
  @joinHigh secondCost 2432 128 1792 (0,0) (322537982266, 72401247425) (328471348358, 80244678936) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc secondCost 2304 128 (328471348358, 80244678936) = (333980968280, 88426459177) := by decide +kernel
theorem throughHigh2304 : highAcc secondCost 2304 2048 (0,0) = (333980968280, 88426459177) :=
  @joinHigh secondCost 2304 128 1920 (0,0) (328471348358, 80244678936) (333980968280, 88426459177) throughHigh2432 high2304

end OppermannP2.HalfGreaves.Reduced.Second
