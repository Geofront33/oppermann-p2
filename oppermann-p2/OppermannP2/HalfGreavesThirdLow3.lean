import OppermannP2.HalfGreavesThirdLow2

namespace OppermannP2.HalfGreaves.Reduced.Third

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1152 768 64 = 14194959568 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1152 0 832 = 293676686038 :=
  @joinLow rowCost 1152 0 768 64 279481726470 14194959568 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1152 832 64 = 13603761711 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1152 0 896 = 307280447749 :=
  @joinLow rowCost 1152 0 832 64 293676686038 13603761711 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1152 896 64 = 13129839149 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1152 0 960 = 320410286898 :=
  @joinLow rowCost 1152 0 896 64 307280447749 13129839149 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1152 960 64 = 12604677385 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1152 0 1024 = 333014964283 :=
  @joinLow rowCost 1152 0 960 64 320410286898 12604677385 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Third
