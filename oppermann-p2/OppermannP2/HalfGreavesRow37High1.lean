import OppermannP2.HalfGreavesRow37High0

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (135257924218, 4597092665) = (145110582507, 6256726801) := by decide +kernel

theorem throughHigh8192 : highAcc rowCost 8192 640 (0,0) = (145110582507, 6256726801) :=
  @joinHigh rowCost 8192 128 512 (0,0) (135257924218, 4597092665) (145110582507, 6256726801) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (145110582507, 6256726801) = (156675801375, 8024362618) := by decide +kernel

theorem throughHigh8064 : highAcc rowCost 8064 768 (0,0) = (156675801375, 8024362618) :=
  @joinHigh rowCost 8064 128 640 (0,0) (145110582507, 6256726801) (156675801375, 8024362618) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (156675801375, 8024362618) = (162291768824, 9900653346) := by decide +kernel

theorem throughHigh7936 : highAcc rowCost 7936 896 (0,0) = (162291768824, 9900653346) :=
  @joinHigh rowCost 7936 128 768 (0,0) (156675801375, 8024362618) (162291768824, 9900653346) throughHigh8064 high7936

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (162291768824, 9900653346) = (170028069872, 11897584122) := by decide +kernel

theorem throughHigh7808 : highAcc rowCost 7808 1024 (0,0) = (170028069872, 11897584122) :=
  @joinHigh rowCost 7808 128 896 (0,0) (162291768824, 9900653346) (170028069872, 11897584122) throughHigh7936 high7808

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
