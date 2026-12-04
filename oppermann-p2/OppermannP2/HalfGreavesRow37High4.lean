import OppermannP2.HalfGreavesRow37High3

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (205526749711, 31067843435) = (208563843085, 33848721009) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 2176 (0,0) = (208563843085, 33848721009) :=
  @joinHigh rowCost 6656 128 2048 (0,0) (205526749711, 31067843435) (208563843085, 33848721009) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (208563843085, 33848721009) = (211330924795, 36706895174) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 2304 (0,0) = (211330924795, 36706895174) :=
  @joinHigh rowCost 6528 128 2176 (0,0) (208563843085, 33848721009) (211330924795, 36706895174) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (211330924795, 36706895174) = (213877081072, 39641001323) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 2432 (0,0) = (213877081072, 39641001323) :=
  @joinHigh rowCost 6400 128 2304 (0,0) (211330924795, 36706895174) (213877081072, 39641001323) throughHigh6528 high6400

set_option maxHeartbeats 0 in
private theorem high6272 : highAcc rowCost 6272 128 (213877081072, 39641001323) = (216170939717, 42649847019) := by decide +kernel

theorem throughHigh6272 : highAcc rowCost 6272 2560 (0,0) = (216170939717, 42649847019) :=
  @joinHigh rowCost 6272 128 2432 (0,0) (213877081072, 39641001323) (216170939717, 42649847019) throughHigh6400 high6272

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
