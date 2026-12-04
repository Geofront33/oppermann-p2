import OppermannP2.HalfGreavesSeventeenthHigh2

namespace OppermannP2.HalfGreaves.Reduced.Seventeenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high4608 : highAcc rowCost 4608 128 (243120457285, 34823541456) = (248857521913, 39028252442) := by decide +kernel

theorem throughHigh4608 : highAcc rowCost 4608 1664 (0,0) = (248857521913, 39028252442) :=
  @joinHigh rowCost 4608 128 1536 (0,0) (243120457285, 34823541456) (248857521913, 39028252442) throughHigh4736 high4608

set_option maxHeartbeats 0 in
private theorem high4480 : highAcc rowCost 4480 128 (248857521913, 39028252442) = (254396155027, 43406106344) := by decide +kernel

theorem throughHigh4480 : highAcc rowCost 4480 1792 (0,0) = (254396155027, 43406106344) :=
  @joinHigh rowCost 4480 128 1664 (0,0) (248857521913, 39028252442) (254396155027, 43406106344) throughHigh4608 high4480

set_option maxHeartbeats 0 in
private theorem high4352 : highAcc rowCost 4352 128 (254396155027, 43406106344) = (259075993071, 47949816686) := by decide +kernel

theorem throughHigh4352 : highAcc rowCost 4352 1920 (0,0) = (259075993071, 47949816686) :=
  @joinHigh rowCost 4352 128 1792 (0,0) (254396155027, 43406106344) (259075993071, 47949816686) throughHigh4480 high4352

set_option maxHeartbeats 0 in
private theorem high4224 : highAcc rowCost 4224 128 (259075993071, 47949816686) = (263421608784, 52658656301) := by decide +kernel

theorem throughHigh4224 : highAcc rowCost 4224 2048 (0,0) = (263421608784, 52658656301) :=
  @joinHigh rowCost 4224 128 1920 (0,0) (259075993071, 47949816686) (263421608784, 52658656301) throughHigh4352 high4224

end OppermannP2.HalfGreaves.Reduced.Seventeenth
