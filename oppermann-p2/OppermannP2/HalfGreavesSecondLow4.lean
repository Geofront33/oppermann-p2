import OppermannP2.HalfGreavesSecondLow3

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low1024 : lowPart secondCost 1152 1024 64 = 12551417197 := by decide +kernel
theorem throughLow1088 : lowPart secondCost 1152 0 1088 = 346667999646 :=
  @joinLow secondCost 1152 0 1024 64 334116582449 12551417197 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart secondCost 1152 1088 64 = 12098135401 := by decide +kernel
theorem throughLow1152 : lowPart secondCost 1152 0 1152 = 358766135047 :=
  @joinLow secondCost 1152 0 1088 64 346667999646 12098135401 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart secondCost 1152 1152 64 = 11687758589 := by decide +kernel
theorem throughLow1216 : lowPart secondCost 1152 0 1216 = 370453893636 :=
  @joinLow secondCost 1152 0 1152 64 358766135047 11687758589 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart secondCost 1152 1216 64 = 11273851722 := by decide +kernel
theorem throughLow1280 : lowPart secondCost 1152 0 1280 = 381727745358 :=
  @joinLow secondCost 1152 0 1216 64 370453893636 11273851722 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Second
