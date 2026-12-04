import OppermannP2.HalfGreavesEleventhLow1

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 11645551695 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 139132791134 :=
  @joinLow rowCost 1536 0 512 64 127487239439 11645551695 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11192978683 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150325769817 :=
  @joinLow rowCost 1536 0 576 64 139132791134 11192978683 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 10787963309 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 161113733126 :=
  @joinLow rowCost 1536 0 640 64 150325769817 10787963309 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 10423973979 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 171537707105 :=
  @joinLow rowCost 1536 0 704 64 161113733126 10423973979 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Eleventh
