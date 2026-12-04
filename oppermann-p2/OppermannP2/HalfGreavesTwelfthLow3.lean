import OppermannP2.HalfGreavesTwelfthLow2

namespace OppermannP2.HalfGreaves.Reduced.Twelfth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 10080924047 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 181806720978 :=
  @joinLow rowCost 1536 0 768 64 171725796931 10080924047 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 9744061617 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191550782595 :=
  @joinLow rowCost 1536 0 832 64 181806720978 9744061617 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 9415234168 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200966016763 :=
  @joinLow rowCost 1536 0 896 64 191550782595 9415234168 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 9125261038 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 210091277801 :=
  @joinLow rowCost 1536 0 960 64 200966016763 9125261038 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Twelfth
