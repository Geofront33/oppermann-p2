import OppermannP2.HalfGreavesSixteenthLow2

namespace OppermannP2.HalfGreaves.Reduced.Sixteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 9549158849 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182355755244 :=
  @joinLow rowCost 1536 0 768 64 172806596395 9549158849 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 9240386841 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 191596142085 :=
  @joinLow rowCost 1536 0 832 64 182355755244 9240386841 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 8938598121 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 200534740206 :=
  @joinLow rowCost 1536 0 896 64 191596142085 8938598121 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 8673096443 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 209207836649 :=
  @joinLow rowCost 1536 0 960 64 200534740206 8673096443 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Sixteenth
