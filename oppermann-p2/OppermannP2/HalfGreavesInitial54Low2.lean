import OppermannP2.HalfGreavesInitial54Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17422362038 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 229347131426 :=
  @joinLow rowCost 1152 0 512 64 211924769388 17422362038 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 16907344711 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 246254476137 :=
  @joinLow rowCost 1152 0 576 64 229347131426 16907344711 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 15966409047 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 262220885184 :=
  @joinLow rowCost 1152 0 640 64 246254476137 15966409047 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15165435957 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 277386321141 :=
  @joinLow rowCost 1152 0 704 64 262220885184 15165435957 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial54
