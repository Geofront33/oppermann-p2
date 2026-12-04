import OppermannP2.HalfGreavesRow38High11

namespace OppermannP2.HalfGreaves.MixedPhysical.Row38

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

open Reduced (lowPart joinLow highAcc joinHigh)

set_option maxHeartbeats 0 in
private theorem high2688 : highAcc rowCost 2688 128 (252962013777, 158282226490) = (253996778515, 164110626633) := by decide +kernel

theorem throughHigh2688 : highAcc rowCost 2688 6272 (0,0) = (253996778515, 164110626633) :=
  @joinHigh rowCost 2688 128 6144 (0,0) (252962013777, 158282226490) (253996778515, 164110626633) throughHigh2816 high2688

set_option maxHeartbeats 0 in
private theorem high2560 : highAcc rowCost 2560 128 (253996778515, 164110626633) = (255006871695, 170100095370) := by decide +kernel

theorem throughHigh2560 : highAcc rowCost 2560 6400 (0,0) = (255006871695, 170100095370) :=
  @joinHigh rowCost 2560 128 6272 (0,0) (253996778515, 164110626633) (255006871695, 170100095370) throughHigh2688 high2560

set_option maxHeartbeats 0 in
private theorem high2432 : highAcc rowCost 2432 128 (255006871695, 170100095370) = (255982449102, 176257872443) := by decide +kernel

theorem throughHigh2432 : highAcc rowCost 2432 6528 (0,0) = (255982449102, 176257872443) :=
  @joinHigh rowCost 2432 128 6400 (0,0) (255006871695, 170100095370) (255982449102, 176257872443) throughHigh2560 high2432

set_option maxHeartbeats 0 in
private theorem high2304 : highAcc rowCost 2304 128 (255982449102, 176257872443) = (256948584363, 182591654610) := by decide +kernel

theorem throughHigh2304 : highAcc rowCost 2304 6656 (0,0) = (256948584363, 182591654610) :=
  @joinHigh rowCost 2304 128 6528 (0,0) (255982449102, 176257872443) (256948584363, 182591654610) throughHigh2432 high2304

end OppermannP2.HalfGreaves.MixedPhysical.Row38
