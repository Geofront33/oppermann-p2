import OppermannP2.HalfGreavesSeventhLow2

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 10726898508 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 184087470943 :=
  @joinLow rowCost 1536 0 768 64 173360572435 10726898508 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 10357258416 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 194444729359 :=
  @joinLow rowCost 1536 0 832 64 184087470943 10357258416 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 9997083434 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 204441812793 :=
  @joinLow rowCost 1536 0 896 64 194444729359 9997083434 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 9679080869 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 214120893662 :=
  @joinLow rowCost 1536 0 960 64 204441812793 9679080869 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Seventh
