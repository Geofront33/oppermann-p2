import OppermannP2.HalfGreavesRow37High13

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high1536 : highAcc rowCost 1536 128 (263594929943, 216222392598) = (264832872222, 223882181421) := by decide +kernel

theorem throughHigh1536 : highAcc rowCost 1536 7296 (0,0) = (264832872222, 223882181421) :=
  @joinHigh rowCost 1536 128 7168 (0,0) (263594929943, 216222392598) (264832872222, 223882181421) throughHigh1664 high1536

set_option maxHeartbeats 0 in
private theorem high1408 : highAcc rowCost 1408 128 (264832872222, 223882181421) = (266241906477, 231810342953) := by decide +kernel

theorem throughHigh1408 : highAcc rowCost 1408 7424 (0,0) = (266241906477, 231810342953) :=
  @joinHigh rowCost 1408 128 7296 (0,0) (264832872222, 223882181421) (266241906477, 231810342953) throughHigh1536 high1408

set_option maxHeartbeats 0 in
private theorem high1280 : highAcc rowCost 1280 128 (266241906477, 231810342953) = (267808669328, 240028449992) := by decide +kernel

theorem throughHigh1280 : highAcc rowCost 1280 7552 (0,0) = (267808669328, 240028449992) :=
  @joinHigh rowCost 1280 128 7424 (0,0) (266241906477, 231810342953) (267808669328, 240028449992) throughHigh1408 high1280

set_option maxHeartbeats 0 in
private theorem high1152 : highAcc rowCost 1152 128 (267808669328, 240028449992) = (269520782490, 248559722784) := by decide +kernel

theorem throughHigh1152 : highAcc rowCost 1152 7680 (0,0) = (269520782490, 248559722784) :=
  @joinHigh rowCost 1152 128 7552 (0,0) (267808669328, 240028449992) (269520782490, 248559722784) throughHigh1280 high1152

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
