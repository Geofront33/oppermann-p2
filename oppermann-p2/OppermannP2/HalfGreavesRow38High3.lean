import OppermannP2.HalfGreavesRow38High2

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high7296 : highAcc rowCost 7296 128 (187625570296, 20294958350) = (192053087563, 22684764578) := by decide +kernel

theorem throughHigh7296 : highAcc rowCost 7296 1664 (0,0) = (192053087563, 22684764578) :=
  @joinHigh rowCost 7296 128 1536 (0,0) (187625570296, 20294958350) (192053087563, 22684764578) throughHigh7424 high7296

set_option maxHeartbeats 0 in
private theorem high7168 : highAcc rowCost 7168 128 (192053087563, 22684764578) = (196327467467, 25161472811) := by decide +kernel

theorem throughHigh7168 : highAcc rowCost 7168 1792 (0,0) = (196327467467, 25161472811) :=
  @joinHigh rowCost 7168 128 1664 (0,0) (192053087563, 22684764578) (196327467467, 25161472811) throughHigh7296 high7168

set_option maxHeartbeats 0 in
private theorem high7040 : highAcc rowCost 7040 128 (196327467467, 25161472811) = (199939081609, 27719568438) := by decide +kernel

theorem throughHigh7040 : highAcc rowCost 7040 1920 (0,0) = (199939081609, 27719568438) :=
  @joinHigh rowCost 7040 128 1792 (0,0) (196327467467, 25161472811) (199939081609, 27719568438) throughHigh7168 high7040

set_option maxHeartbeats 0 in
private theorem high6912 : highAcc rowCost 6912 128 (199939081609, 27719568438) = (203292763301, 30357579263) := by decide +kernel

theorem throughHigh6912 : highAcc rowCost 6912 2048 (0,0) = (203292763301, 30357579263) :=
  @joinHigh rowCost 6912 128 1920 (0,0) (199939081609, 27719568438) (203292763301, 30357579263) throughHigh7040 high6912

end OppermannP2.HalfGreaves.MixedPhysical.Row38
