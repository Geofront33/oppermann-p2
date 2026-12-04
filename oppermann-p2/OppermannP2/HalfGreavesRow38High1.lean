import OppermannP2.HalfGreavesRow38High0

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high8320 : highAcc rowCost 8320 128 (133787729390, 4496443391) = (143533293567, 6119274804) := by decide +kernel

theorem throughHigh8320 : highAcc rowCost 8320 640 (0,0) = (143533293567, 6119274804) :=
  @joinHigh rowCost 8320 128 512 (0,0) (133787729390, 4496443391) (143533293567, 6119274804) throughHigh8448 high8320

set_option maxHeartbeats 0 in
private theorem high8192 : highAcc rowCost 8192 128 (143533293567, 6119274804) = (154972803534, 7847481063) := by decide +kernel

theorem throughHigh8192 : highAcc rowCost 8192 768 (0,0) = (154972803534, 7847481063) :=
  @joinHigh rowCost 8192 128 640 (0,0) (143533293567, 6119274804) (154972803534, 7847481063) throughHigh8320 high8192

set_option maxHeartbeats 0 in
private theorem high8064 : highAcc rowCost 8064 128 (154972803534, 7847481063) = (160527727858, 9681668623) := by decide +kernel

theorem throughHigh8064 : highAcc rowCost 8064 896 (0,0) = (160527727858, 9681668623) :=
  @joinHigh rowCost 8064 128 768 (0,0) (154972803534, 7847481063) (160527727858, 9681668623) throughHigh8192 high8064

set_option maxHeartbeats 0 in
private theorem high7936 : highAcc rowCost 7936 128 (160527727858, 9681668623) = (168179938678, 11633515699) := by decide +kernel

theorem throughHigh7936 : highAcc rowCost 7936 1024 (0,0) = (168179938678, 11633515699) :=
  @joinHigh rowCost 7936 128 896 (0,0) (160527727858, 9681668623) (168179938678, 11633515699) throughHigh8064 high7936

end OppermannP2.HalfGreaves.MixedPhysical.Row38
