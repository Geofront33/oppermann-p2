import OppermannP2.HalfGreavesInitial47Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17993465476 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 224913266185 :=
  @joinLow rowCost 1152 0 512 64 206919800709 17993465476 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 17513514654 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 242426780839 :=
  @joinLow rowCost 1152 0 576 64 224913266185 17513514654 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 16595710539 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 259022491378 :=
  @joinLow rowCost 1152 0 640 64 242426780839 16595710539 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15825044339 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 274847535717 :=
  @joinLow rowCost 1152 0 704 64 259022491378 15825044339 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial47
