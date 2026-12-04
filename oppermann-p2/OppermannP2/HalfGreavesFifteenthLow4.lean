import OppermannP2.HalfGreavesFifteenthLow3

namespace OppermannP2.HalfGreaves.Reduced.Fifteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 8613926487 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 218313528842 :=
  @joinLow rowCost 1536 0 1024 64 209699602355 8613926487 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 8351160141 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 226664688983 :=
  @joinLow rowCost 1536 0 1088 64 218313528842 8351160141 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 8110993333 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 234775682316 :=
  @joinLow rowCost 1536 0 1152 64 226664688983 8110993333 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 7886893197 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 242662575513 :=
  @joinLow rowCost 1536 0 1216 64 234775682316 7886893197 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Fifteenth
