import OppermannP2.HalfGreavesNinthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Ninth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high5120 : highAcc rowCost 5120 128 (0, 0) = (143452541965, 1469461925) := by decide +kernel

theorem throughHigh5120 : highAcc rowCost 5120 128 (0,0) = (143452541965, 1469461925) :=
  high5120

set_option maxHeartbeats 0 in
private theorem high4992 : highAcc rowCost 4992 128 (143452541965, 1469461925) = (152270396487, 3924521664) := by decide +kernel

theorem throughHigh4992 : highAcc rowCost 4992 256 (0,0) = (152270396487, 3924521664) :=
  @joinHigh rowCost 4992 128 128 (0,0) (143452541965, 1469461925) (152270396487, 3924521664) throughHigh5120 high4992

set_option maxHeartbeats 0 in
private theorem high4864 : highAcc rowCost 4864 128 (152270396487, 3924521664) = (167256099125, 6582406682) := by decide +kernel

theorem throughHigh4864 : highAcc rowCost 4864 384 (0,0) = (167256099125, 6582406682) :=
  @joinHigh rowCost 4864 128 256 (0,0) (152270396487, 3924521664) (167256099125, 6582406682) throughHigh4992 high4864

set_option maxHeartbeats 0 in
private theorem high4736 : highAcc rowCost 4736 128 (167256099125, 6582406682) = (195372557204, 9603667478) := by decide +kernel

theorem throughHigh4736 : highAcc rowCost 4736 512 (0,0) = (195372557204, 9603667478) :=
  @joinHigh rowCost 4736 128 384 (0,0) (167256099125, 6582406682) (195372557204, 9603667478) throughHigh4864 high4736

end OppermannP2.HalfGreaves.Reduced.Ninth
