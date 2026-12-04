import OppermannP2.HalfGreavesSecondLow2

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem low768 : lowPart secondCost 1152 768 64 = 14703213134 := by decide +kernel
theorem throughLow832 : lowPart secondCost 1152 0 832 = 293459494123 :=
  @joinLow secondCost 1152 0 768 64 278756280989 14703213134 throughLow768 low768

set_option maxHeartbeats 0 in
private theorem low832 : lowPart secondCost 1152 832 64 = 14075600175 := by decide +kernel
theorem throughLow896 : lowPart secondCost 1152 0 896 = 307535094298 :=
  @joinLow secondCost 1152 0 832 64 293459494123 14075600175 throughLow832 low832

set_option maxHeartbeats 0 in
private theorem low896 : lowPart secondCost 1152 896 64 = 13569851511 := by decide +kernel
theorem throughLow960 : lowPart secondCost 1152 0 960 = 321104945809 :=
  @joinLow secondCost 1152 0 896 64 307535094298 13569851511 throughLow896 low896

set_option maxHeartbeats 0 in
private theorem low960 : lowPart secondCost 1152 960 64 = 13011636640 := by decide +kernel
theorem throughLow1024 : lowPart secondCost 1152 0 1024 = 334116582449 :=
  @joinLow secondCost 1152 0 960 64 321104945809 13011636640 throughLow960 low960

end OppermannP2.HalfGreaves.Reduced.Second
