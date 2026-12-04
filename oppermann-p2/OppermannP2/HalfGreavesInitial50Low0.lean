import OppermannP2.HalfGreavesInitial50Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial50

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 32318537499 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 32318537499 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 32198534290 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 64517071789 :=
  @joinLow rowCost 1152 0 64 64 32318537499 32198534290 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 29277127826 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 93794199615 :=
  @joinLow rowCost 1152 0 128 64 64517071789 29277127826 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 28747676889 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 122541876504 :=
  @joinLow rowCost 1152 0 192 64 93794199615 28747676889 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial50
