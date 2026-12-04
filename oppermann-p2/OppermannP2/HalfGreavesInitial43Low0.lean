import OppermannP2.HalfGreavesInitial43Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial43

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 31333608101 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 31333608101 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 31169686351 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 62503294452 :=
  @joinLow rowCost 1152 0 64 64 31333608101 31169686351 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 28299796878 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 90803091330 :=
  @joinLow rowCost 1152 0 128 64 62503294452 28299796878 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 27748404537 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 118551495867 :=
  @joinLow rowCost 1152 0 192 64 90803091330 27748404537 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial43
