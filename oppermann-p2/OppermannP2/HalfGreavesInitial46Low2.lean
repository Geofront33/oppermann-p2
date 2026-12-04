import OppermannP2.HalfGreavesInitial46Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 18180396154 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 224538879654 :=
  @joinLow rowCost 1152 0 512 64 206358483500 18180396154 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 17713921778 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 242252801432 :=
  @joinLow rowCost 1152 0 576 64 224538879654 17713921778 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 16804809346 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 259057610778 :=
  @joinLow rowCost 1152 0 640 64 242252801432 16804809346 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 16043939866 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 275101550644 :=
  @joinLow rowCost 1152 0 704 64 259057610778 16043939866 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial46
