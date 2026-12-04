import OppermannP2.HalfGreavesInitial44Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 18700646335 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 224217118065 :=
  @joinLow rowCost 1152 0 512 64 205516471730 18700646335 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 18228329734 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 242445447799 :=
  @joinLow rowCost 1152 0 576 64 224217118065 18228329734 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 17274838119 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 259720285918 :=
  @joinLow rowCost 1152 0 640 64 242445447799 17274838119 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 16476877293 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 276197163211 :=
  @joinLow rowCost 1152 0 704 64 259720285918 16476877293 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial44
