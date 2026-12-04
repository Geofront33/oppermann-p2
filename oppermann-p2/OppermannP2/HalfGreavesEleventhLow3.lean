import OppermannP2.HalfGreavesEleventhLow2

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 10114456128 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 181652163233 :=
  @joinLow rowCost 1536 0 768 64 171537707105 10114456128 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 9779295621 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191431458854 :=
  @joinLow rowCost 1536 0 832 64 181652163233 9779295621 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 9452271550 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200883730404 :=
  @joinLow rowCost 1536 0 896 64 191431458854 9452271550 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 9164325552 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 210048055956 :=
  @joinLow rowCost 1536 0 960 64 200883730404 9164325552 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Eleventh
