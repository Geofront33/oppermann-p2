import OppermannP2.HalfGreavesNinthLow2

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 10407297158 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 182740319649 :=
  @joinLow rowCost 1536 0 768 64 172333022491 10407297158 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 10055871004 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 192796190653 :=
  @joinLow rowCost 1536 0 832 64 182740319649 10055871004 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 9713212739 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 202509403392 :=
  @joinLow rowCost 1536 0 896 64 192796190653 9713212739 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 9411098404 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 211920501796 :=
  @joinLow rowCost 1536 0 960 64 202509403392 9411098404 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Ninth
