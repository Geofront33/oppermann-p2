import OppermannP2.HalfGreavesEleventhLow3

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low1024 : lowPart rowCost 1536 1024 64 = 8914658270 := by decide +kernel

theorem throughLow1088 : lowPart rowCost 1536 0 1088 = 218962714226 :=
  @joinLow rowCost 1536 0 1024 64 210048055956 8914658270 throughLow1024 low1024

set_option maxHeartbeats 0 in
private theorem low1088 : lowPart rowCost 1536 1088 64 = 8644026951 := by decide +kernel

theorem throughLow1152 : lowPart rowCost 1536 0 1152 = 227606741177 :=
  @joinLow rowCost 1536 0 1088 64 218962714226 8644026951 throughLow1088 low1088

set_option maxHeartbeats 0 in
private theorem low1152 : lowPart rowCost 1536 1152 64 = 8397215622 := by decide +kernel

theorem throughLow1216 : lowPart rowCost 1536 0 1216 = 236003956799 :=
  @joinLow rowCost 1536 0 1152 64 227606741177 8397215622 throughLow1152 low1152

set_option maxHeartbeats 0 in
private theorem low1216 : lowPart rowCost 1536 1216 64 = 8167548283 := by decide +kernel

theorem throughLow1280 : lowPart rowCost 1536 0 1280 = 244171505082 :=
  @joinLow rowCost 1536 0 1216 64 236003956799 8167548283 throughLow1216 low1216

end OppermannP2.HalfGreaves.Reduced.Eleventh
