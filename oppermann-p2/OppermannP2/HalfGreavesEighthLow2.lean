import OppermannP2.HalfGreavesEighthLow1

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 12421019885 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 139089220633 :=
  @joinLow rowCost 1536 0 512 64 126668200748 12421019885 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11920423504 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 151009644137 :=
  @joinLow rowCost 1536 0 576 64 139089220633 11920423504 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 11471389925 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 162481034062 :=
  @joinLow rowCost 1536 0 640 64 151009644137 11471389925 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 11066789869 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173547823931 :=
  @joinLow rowCost 1536 0 704 64 162481034062 11066789869 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Eighth
