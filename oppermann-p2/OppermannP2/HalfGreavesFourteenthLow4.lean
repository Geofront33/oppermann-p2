import OppermannP2.HalfGreavesFourteenthLow3

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 8652793061 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 218209278592 :=
  @joinLow rowCost 1536 0 1024 64 209556485531 8652793061 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 8391693392 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 226600971984 :=
  @joinLow rowCost 1536 0 1088 64 218209278592 8391693392 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 8153367851 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 234754339835 :=
  @joinLow rowCost 1536 0 1152 64 226600971984 8153367851 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 7931290100 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 242685629935 :=
  @joinLow rowCost 1536 0 1216 64 234754339835 7931290100 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Fourteenth
