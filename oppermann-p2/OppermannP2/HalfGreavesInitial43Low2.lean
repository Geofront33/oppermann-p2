import OppermannP2.HalfGreavesInitial43Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 18945502661 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 224240820017 :=
  @joinLow rowCost 1152 0 512 64 205295317356 18945502661 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 18463818827 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 242704638844 :=
  @joinLow rowCost 1152 0 576 64 224240820017 18463818827 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 17526807898 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 260231446742 :=
  @joinLow rowCost 1152 0 640 64 242704638844 17526807898 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 16738370516 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 276969817258 :=
  @joinLow rowCost 1152 0 704 64 260231446742 16738370516 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial43
