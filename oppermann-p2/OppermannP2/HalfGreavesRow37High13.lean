import OppermannP2.HalfGreavesRow37High12

namespace OppermannP2.HalfGreaves.SubpacketBound.ExactRow37

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (259772195180, 187901803269) = (260712674811, 194662701670) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 6784 (0,0) = (260712674811, 194662701670) :=
  @joinHigh rowCost 2048 128 6656 (0,0) (259772195180, 187901803269) (260712674811, 194662701670) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (260712674811, 194662701670) = (261634707448, 201628855265) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 6912 (0,0) = (261634707448, 201628855265) :=
  @joinHigh rowCost 1920 128 6784 (0,0) (260712674811, 194662701670) (261634707448, 201628855265) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (261634707448, 201628855265) = (262543235890, 208810826209) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 7040 (0,0) = (262543235890, 208810826209) :=
  @joinHigh rowCost 1792 128 6912 (0,0) (261634707448, 201628855265) (262543235890, 208810826209) throughHigh1920 high1792

set_option maxHeartbeats 0 in
private theorem high1664 : highAcc rowCost 1664 128 (262543235890, 208810826209) = (263594929943, 216222392598) := by decide +kernel

theorem throughHigh1664 : highAcc rowCost 1664 7168 (0,0) = (263594929943, 216222392598) :=
  @joinHigh rowCost 1664 128 7040 (0,0) (262543235890, 208810826209) (263594929943, 216222392598) throughHigh1792 high1664

end OppermannP2.HalfGreaves.SubpacketBound.ExactRow37
