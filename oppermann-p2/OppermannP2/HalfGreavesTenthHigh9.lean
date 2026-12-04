import OppermannP2.HalfGreavesTenthHigh8

namespace OppermannP2.HalfGreaves.Reduced.Tenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high640 : highAcc rowCost 640 128 (344556965650, 240391266794) = (346986870687, 252967172864) := by decide +kernel

theorem throughHigh640 : highAcc rowCost 640 4736 (0,0) = (346986870687, 252967172864) :=
  @joinHigh rowCost 640 128 4608 (0,0) (344556965650, 240391266794) (346986870687, 252967172864) throughHigh768 high640

set_option maxHeartbeats 0 in
private theorem high512 : highAcc rowCost 512 128 (346986870687, 252967172864) = (348826127977, 266095973434) := by decide +kernel

theorem throughHigh512 : highAcc rowCost 512 4864 (0,0) = (348826127977, 266095973434) :=
  @joinHigh rowCost 512 128 4736 (0,0) (346986870687, 252967172864) (348826127977, 266095973434) throughHigh640 high512

set_option maxHeartbeats 0 in
private theorem high384 : highAcc rowCost 384 128 (348826127977, 266095973434) = (351089080646, 279817125707) := by decide +kernel

theorem throughHigh384 : highAcc rowCost 384 4992 (0,0) = (351089080646, 279817125707) :=
  @joinHigh rowCost 384 128 4864 (0,0) (348826127977, 266095973434) (351089080646, 279817125707) throughHigh512 high384

set_option maxHeartbeats 0 in
private theorem high256 : highAcc rowCost 256 128 (351089080646, 279817125707) = (354212371485, 294212767575) := by decide +kernel

theorem throughHigh256 : highAcc rowCost 256 5120 (0,0) = (354212371485, 294212767575) :=
  @joinHigh rowCost 256 128 4992 (0,0) (351089080646, 279817125707) (354212371485, 294212767575) throughHigh384 high256

end OppermannP2.HalfGreaves.Reduced.Tenth
