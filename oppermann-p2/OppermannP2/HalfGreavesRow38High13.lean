import OppermannP2.HalfGreavesRow38High12

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high2176 : highAcc rowCost 2176 128 (256948584363, 182591654610) = (257878841389, 189109727076) := by decide +kernel

theorem throughHigh2176 : highAcc rowCost 2176 6784 (0,0) = (257878841389, 189109727076) :=
  @joinHigh rowCost 2176 128 6656 (0,0) (256948584363, 182591654610) (257878841389, 189109727076) throughHigh2304 high2176

set_option maxHeartbeats 0 in
private theorem high2048 : highAcc rowCost 2048 128 (257878841389, 189109727076) = (258790851932, 195821149346) := by decide +kernel

theorem throughHigh2048 : highAcc rowCost 2048 6912 (0,0) = (258790851932, 195821149346) :=
  @joinHigh rowCost 2048 128 6784 (0,0) (257878841389, 189109727076) (258790851932, 195821149346) throughHigh2176 high2048

set_option maxHeartbeats 0 in
private theorem high1920 : highAcc rowCost 1920 128 (258790851932, 195821149346) = (259689505065, 202735573932) := by decide +kernel

theorem throughHigh1920 : highAcc rowCost 1920 7040 (0,0) = (259689505065, 202735573932) :=
  @joinHigh rowCost 1920 128 6912 (0,0) (258790851932, 195821149346) (259689505065, 202735573932) throughHigh2048 high1920

set_option maxHeartbeats 0 in
private theorem high1792 : highAcc rowCost 1792 128 (259689505065, 202735573932) = (260593193842, 209864643747) := by decide +kernel

theorem throughHigh1792 : highAcc rowCost 1792 7168 (0,0) = (260593193842, 209864643747) :=
  @joinHigh rowCost 1792 128 7040 (0,0) (259689505065, 202735573932) (260593193842, 209864643747) throughHigh1920 high1792

end OppermannP2.HalfGreaves.MixedPhysical.Row38
