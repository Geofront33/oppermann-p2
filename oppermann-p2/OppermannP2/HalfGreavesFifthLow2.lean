import OppermannP2.HalfGreavesFifthLow1

namespace OppermannP2.HalfGreaves.Reduced.Fifth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17408531290 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 233006095478 :=
  @joinLow rowCost 1152 0 512 64 215597564188 17408531290 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 16889218276 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 249895313754 :=
  @joinLow rowCost 1152 0 576 64 233006095478 16889218276 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 15943307130 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 265838620884 :=
  @joinLow rowCost 1152 0 640 64 249895313754 15943307130 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15136370797 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 280974991681 :=
  @joinLow rowCost 1152 0 704 64 265838620884 15136370797 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Fifth
