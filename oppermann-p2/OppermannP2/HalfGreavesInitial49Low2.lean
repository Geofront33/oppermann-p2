import OppermannP2.HalfGreavesInitial49Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17722504731 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 225944334979 :=
  @joinLow rowCost 1152 0 512 64 208221830248 17722504731 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 17225380932 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 243169715911 :=
  @joinLow rowCost 1152 0 576 64 225944334979 17225380932 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 16296220953 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 259465936864 :=
  @joinLow rowCost 1152 0 640 64 243169715911 16296220953 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15510335120 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 274976271984 :=
  @joinLow rowCost 1152 0 704 64 259465936864 15510335120 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial49
