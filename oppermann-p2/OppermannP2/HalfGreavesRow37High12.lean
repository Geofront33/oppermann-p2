import OppermannP2.HalfGreavesRow37High11

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (255741816127, 162724735220) = (256787951905, 168755856079) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 6272 (0,0) = (256787951905, 168755856079) :=
  @joinHigh rowCost 2560 128 6144 (0,0) (255741816127, 162724735220) (256787951905, 168755856079) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (256787951905, 168755856079) = (257809145010, 174957082550) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 6400 (0,0) = (257809145010, 174957082550) :=
  @joinHigh rowCost 2432 128 6272 (0,0) (256787951905, 168755856079) (257809145010, 174957082550) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (257809145010, 174957082550) = (258795443048, 181336273675) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 6528 (0,0) = (258795443048, 181336273675) :=
  @joinHigh rowCost 2304 128 6400 (0,0) (257809145010, 174957082550) (258795443048, 181336273675) throughHigh2432 high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (258795443048, 181336273675) = (259772195180, 187901803269) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 6656 (0,0) = (259772195180, 187901803269) :=
  @joinHigh rowCost 2176 128 6528 (0,0) (258795443048, 181336273675) (259772195180, 187901803269) throughHigh2304 high2176

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
