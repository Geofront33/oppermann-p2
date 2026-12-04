import OppermannP2.HalfGreavesSecondHigh6

namespace OppermannP2.HalfGreaves.Reduced.Second

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000

set_option maxHeartbeats 0 in
private theorem high640 : highAcc secondCost 640 128 (382847913744, 216897246154) = (386154526002, 230887947191) := by decide +kernel
theorem throughHigh640 : highAcc secondCost 640 3712 (0,0) = (386154526002, 230887947191) :=
  @joinHigh secondCost 640 128 3584 (0,0) (382847913744, 216897246154) (386154526002, 230887947191) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc secondCost 512 128 (386154526002, 230887947191) = (389585870290, 245516306572) := by decide +kernel
theorem throughHigh512 : highAcc secondCost 512 3840 (0,0) = (389585870290, 245516306572) :=
  @joinHigh secondCost 512 128 3712 (0,0) (386154526002, 230887947191) (389585870290, 245516306572) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc secondCost 384 128 (389585870290, 245516306572) = (393371033709, 260881323116) := by decide +kernel
theorem throughHigh384 : highAcc secondCost 384 3968 (0,0) = (393371033709, 260881323116) :=
  @joinHigh secondCost 384 128 3840 (0,0) (389585870290, 245516306572) (393371033709, 260881323116) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc secondCost 256 128 (393371033709, 260881323116) = (396016542930, 276982200834) := by decide +kernel
theorem throughHigh256 : highAcc secondCost 256 4096 (0,0) = (396016542930, 276982200834) :=
  @joinHigh secondCost 256 128 3968 (0,0) (393371033709, 260881323116) (396016542930, 276982200834) throughHigh384 high256

end OppermannP2.HalfGreaves.Reduced.Second
