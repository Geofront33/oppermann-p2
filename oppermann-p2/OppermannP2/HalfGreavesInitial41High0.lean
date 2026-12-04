import OppermannP2.HalfGreavesInitial41Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (0, 0) = (220427076677, 3488496216) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 128 (0,0) = (220427076677, 3488496216) :=
  high2304

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (220427076677, 3488496216) = (233976462895, 9362563901) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 256 (0,0) = (233976462895, 9362563901) :=
  @joinHigh rowCost 2176 128 128 (0,0) (220427076677, 3488496216) (233976462895, 9362563901) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (233976462895, 9362563901) = (257003274265, 15781304687) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 384 (0,0) = (257003274265, 15781304687) :=
  @joinHigh rowCost 2048 128 256 (0,0) (233976462895, 9362563901) (257003274265, 15781304687) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (257003274265, 15781304687) = (300206612289, 23148794099) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 512 (0,0) = (300206612289, 23148794099) :=
  @joinHigh rowCost 1920 128 384 (0,0) (257003274265, 15781304687) (300206612289, 23148794099) throughHigh2048 high1920

end OppermannP2.HalfGreaves.Reduced.Initial41
