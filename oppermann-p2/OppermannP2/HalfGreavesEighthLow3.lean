import OppermannP2.HalfGreavesEighthLow2

namespace OppermannP2.HalfGreaves.Reduced.Eighth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low768 : lowPart rowCost 1536 768 64 = 10713583957 := by decide +kernel

theorem throughLow832 : lowPart rowCost 1536 0 832 = 184261407888 :=
  @joinLow rowCost 1536 0 768 64 173547823931 10713583957 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart rowCost 1536 832 64 = 10341579169 := by decide +kernel

theorem throughLow896 : lowPart rowCost 1536 0 896 = 194602987057 :=
  @joinLow rowCost 1536 0 832 64 184261407888 10341579169 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart rowCost 1536 896 64 = 9978919053 := by decide +kernel

theorem throughLow960 : lowPart rowCost 1536 0 960 = 204581906110 :=
  @joinLow rowCost 1536 0 896 64 194602987057 9978919053 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart rowCost 1536 960 64 = 9658228953 := by decide +kernel

theorem throughLow1024 : lowPart rowCost 1536 0 1024 = 214240135063 :=
  @joinLow rowCost 1536 0 960 64 204581906110 9658228953 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Eighth
