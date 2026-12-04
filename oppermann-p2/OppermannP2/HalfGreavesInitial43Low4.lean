import OppermannP2.HalfGreavesInitial43Low3

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1152 1024 64 = 14094632965 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1152 0 1088 = 352708760567 :=
  @joinLow rowCost 1152 0 1024 64 338614127602 14094632965 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1152 1088 64 = 13608035889 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1152 0 1152 = 366316796456 :=
  @joinLow rowCost 1152 0 1088 64 352708760567 13608035889 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1152 1152 64 = 13180310389 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1152 0 1216 = 379497106845 :=
  @joinLow rowCost 1152 0 1152 64 366316796456 13180310389 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1152 1216 64 = 12759995725 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1152 0 1280 = 392257102570 :=
  @joinLow rowCost 1152 0 1216 64 379497106845 12759995725 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Initial43
