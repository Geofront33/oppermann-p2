import OppermannP2.HalfGreavesRow38High1

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high7808 : highAcc rowCost 7808 128 (168179938678, 11633515699) = (172571877986, 13671561433) := by decide +kernel

theorem throughHigh7808 : highAcc rowCost 7808 1152 (0,0) = (172571877986, 13671561433) :=
  @joinHigh rowCost 7808 128 1024 (0,0) (168179938678, 11633515699) (172571877986, 13671561433) throughHigh7936 high7808

set_option maxHeartbeats 0 in
private theorem high7680 : highAcc rowCost 7680 128 (172571877986, 13671561433) = (176850814408, 15788818913) := by decide +kernel

theorem throughHigh7680 : highAcc rowCost 7680 1280 (0,0) = (176850814408, 15788818913) :=
  @joinHigh rowCost 7680 128 1152 (0,0) (172571877986, 13671561433) (176850814408, 15788818913) throughHigh7808 high7680

set_option maxHeartbeats 0 in
private theorem high7552 : highAcc rowCost 7552 128 (176850814408, 15788818913) = (182581435452, 17994526483) := by decide +kernel

theorem throughHigh7552 : highAcc rowCost 7552 1408 (0,0) = (182581435452, 17994526483) :=
  @joinHigh rowCost 7552 128 1280 (0,0) (176850814408, 15788818913) (182581435452, 17994526483) throughHigh7680 high7552

set_option maxHeartbeats 0 in
private theorem high7424 : highAcc rowCost 7424 128 (182581435452, 17994526483) = (187625570296, 20294958350) := by decide +kernel

theorem throughHigh7424 : highAcc rowCost 7424 1536 (0,0) = (187625570296, 20294958350) :=
  @joinHigh rowCost 7424 128 1408 (0,0) (182581435452, 17994526483) (187625570296, 20294958350) throughHigh7552 high7424

end OppermannP2.HalfGreaves.MixedPhysical.Row38
