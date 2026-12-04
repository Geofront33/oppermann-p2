import OppermannP2.HalfGreavesTenthLow2

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 10382829089 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182908973198 :=
  @joinLow rowCost 1536 0 768 64 172526144109 10382829089 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 10029397709 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 192938370907 :=
  @joinLow rowCost 1536 0 832 64 182908973198 10029397709 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 9684618323 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 202622989230 :=
  @joinLow rowCost 1536 0 896 64 192938370907 9684618323 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 9380172760 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 212003161990 :=
  @joinLow rowCost 1536 0 960 64 202622989230 9380172760 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Tenth
