import OppermannP2.HalfGreavesRow38High3

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high6784 : highAcc rowCost 6784 128 (203292763301, 30357579263) = (206296844791, 33071793907) := by decide +kernel

theorem throughHigh6784 : highAcc rowCost 6784 2176 (0,0) = (206296844791, 33071793907) :=
  @joinHigh rowCost 6784 128 2048 (0,0) (203292763301, 30357579263) (206296844791, 33071793907) throughHigh6912 high6784

set_option maxHeartbeats 0 in
private theorem high6656 : highAcc rowCost 6656 128 (206296844791, 33071793907) = (209033849526, 35860949522) := by decide +kernel

theorem throughHigh6656 : highAcc rowCost 6656 2304 (0,0) = (209033849526, 35860949522) :=
  @joinHigh rowCost 6656 128 2176 (0,0) (206296844791, 33071793907) (209033849526, 35860949522) throughHigh6784 high6656

set_option maxHeartbeats 0 in
private theorem high6528 : highAcc rowCost 6528 128 (209033849526, 35860949522) = (211552330191, 38723673449) := by decide +kernel

theorem throughHigh6528 : highAcc rowCost 6528 2432 (0,0) = (211552330191, 38723673449) :=
  @joinHigh rowCost 6528 128 2304 (0,0) (209033849526, 35860949522) (211552330191, 38723673449) throughHigh6656 high6528

set_option maxHeartbeats 0 in
private theorem high6400 : highAcc rowCost 6400 128 (211552330191, 38723673449) = (213821255589, 41658760072) := by decide +kernel

theorem throughHigh6400 : highAcc rowCost 6400 2560 (0,0) = (213821255589, 41658760072) :=
  @joinHigh rowCost 6400 128 2432 (0,0) (211552330191, 38723673449) (213821255589, 41658760072) throughHigh6528 high6400

end OppermannP2.HalfGreaves.MixedPhysical.Row38
