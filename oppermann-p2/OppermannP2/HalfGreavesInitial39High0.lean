import OppermannP2.HalfGreavesInitial39Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (0, 0) = (231731029327, 3858564073) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 128 (0,0) = (231731029327, 3858564073) :=
  high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (231731029327, 3858564073) = (245975255864, 10363317174) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 256 (0,0) = (245975255864, 10363317174) :=
  @joinHigh rowCost 1920 128 128 (0,0) (231731029327, 3858564073) (245975255864, 10363317174) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (245975255864, 10363317174) = (270182929355, 17481135487) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 384 (0,0) = (270182929355, 17481135487) :=
  @joinHigh rowCost 1792 128 256 (0,0) (245975255864, 10363317174) (270182929355, 17481135487) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (270182929355, 17481135487) = (315601823175, 25663067256) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 512 (0,0) = (315601823175, 25663067256) :=
  @joinHigh rowCost 1664 128 384 (0,0) (270182929355, 17481135487) (315601823175, 25663067256) throughHigh1792 high1664

end OppermannP2.HalfGreaves.Reduced.Initial39
