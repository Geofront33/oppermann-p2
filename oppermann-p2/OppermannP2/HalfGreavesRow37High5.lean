import OppermannP2.HalfGreavesRow37High4

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6144 : highAcc rowCost 6144 128 (216170939717, 42649847019) = (218291046890, 45732520602) := by decide +kernel

theorem throughHigh6144 : highAcc rowCost 6144 2688 (0,0) = (218291046890, 45732520602) :=
  @joinHigh rowCost 6144 128 2560 (0,0) (216170939717, 42649847019) (218291046890, 45732520602) throughHigh6272 high6144

set_option maxHeartbeats 0 in
private theorem high6016 : highAcc rowCost 6016 128 (218291046890, 45732520602) = (220239223861, 48888749300) := by decide +kernel

theorem throughHigh6016 : highAcc rowCost 6016 2816 (0,0) = (220239223861, 48888749300) :=
  @joinHigh rowCost 6016 128 2688 (0,0) (218291046890, 45732520602) (220239223861, 48888749300) throughHigh6144 high6016

set_option maxHeartbeats 0 in
private theorem high5888 : highAcc rowCost 5888 128 (220239223861, 48888749300) = (222088559741, 52118704382) := by decide +kernel

theorem throughHigh5888 : highAcc rowCost 5888 2944 (0,0) = (222088559741, 52118704382) :=
  @joinHigh rowCost 5888 128 2816 (0,0) (220239223861, 48888749300) (222088559741, 52118704382) throughHigh6016 high5888

set_option maxHeartbeats 0 in
private theorem high5760 : highAcc rowCost 5760 128 (222088559741, 52118704382) = (223829233001, 55422920473) := by decide +kernel

theorem throughHigh5760 : highAcc rowCost 5760 3072 (0,0) = (223829233001, 55422920473) :=
  @joinHigh rowCost 5760 128 2944 (0,0) (222088559741, 52118704382) (223829233001, 55422920473) throughHigh5888 high5760

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
