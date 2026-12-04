import OppermannP2.HalfGreavesSeventhLow1

namespace OppermannP2.HalfGreaves.Reduced.Seventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low512 : lowPart rowCost 1536 512 64 = 12426436910 := by decide +kernel

theorem throughLow576 : lowPart rowCost 1536 0 576 = 138874224249 :=
  @joinLow rowCost 1536 0 512 64 126447787339 12426436910 throughLow512 low512

set_option maxHeartbeats 0 in
private theorem low576 : lowPart rowCost 1536 576 64 = 11927657237 := by decide +kernel

theorem throughLow640 : lowPart rowCost 1536 0 640 = 150801881486 :=
  @joinLow rowCost 1536 0 576 64 138874224249 11927657237 throughLow576 low576

set_option maxHeartbeats 0 in
private theorem low640 : lowPart rowCost 1536 640 64 = 11480586384 := by decide +kernel

theorem throughLow704 : lowPart rowCost 1536 0 704 = 162282467870 :=
  @joinLow rowCost 1536 0 640 64 150801881486 11480586384 throughLow640 low640

set_option maxHeartbeats 0 in
private theorem low704 : lowPart rowCost 1536 704 64 = 11078104565 := by decide +kernel

theorem throughLow768 : lowPart rowCost 1536 0 768 = 173360572435 :=
  @joinLow rowCost 1536 0 704 64 162282467870 11078104565 throughLow704 low704

end OppermannP2.HalfGreaves.Reduced.Seventh
