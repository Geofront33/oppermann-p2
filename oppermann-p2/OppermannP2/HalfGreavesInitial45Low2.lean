import OppermannP2.HalfGreavesInitial45Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 18412983468 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 224295233466 :=
  @joinLow rowCost 1152 0 512 64 205882249998 18412983468 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 17961950519 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 242257183985 :=
  @joinLow rowCost 1152 0 576 64 224295233466 17961950519 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 17063642944 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 259320826929 :=
  @joinLow rowCost 1152 0 640 64 242257183985 17063642944 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 16270568125 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 275591395054 :=
  @joinLow rowCost 1152 0 704 64 259320826929 16270568125 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial45
