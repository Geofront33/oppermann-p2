import OppermannP2.HalfGreavesInitial48Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17842781792 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 225389210756 :=
  @joinLow rowCost 1152 0 512 64 207546428964 17842781792 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 17352994952 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 242742205708 :=
  @joinLow rowCost 1152 0 576 64 225389210756 17352994952 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 16429139839 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 259171345547 :=
  @joinLow rowCost 1152 0 640 64 242742205708 16429139839 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15649562768 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 274820908315 :=
  @joinLow rowCost 1152 0 704 64 259171345547 15649562768 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial48
