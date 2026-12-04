import OppermannP2.HalfGreavesInitial50Low1

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1152 512 64 = 17627235301 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1152 0 576 = 226559350408 :=
  @joinLow rowCost 1152 0 512 64 208932115107 17627235301 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1152 576 64 = 17124371664 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1152 0 640 = 243683722072 :=
  @joinLow rowCost 1152 0 576 64 226559350408 17124371664 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1152 640 64 = 16191453163 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1152 0 704 = 259875175235 :=
  @joinLow rowCost 1152 0 640 64 243683722072 16191453163 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1152 704 64 = 15400927906 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1152 0 768 = 275276103141 :=
  @joinLow rowCost 1152 0 704 64 259875175235 15400927906 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Initial50
