import OppermannP2.HalfGreavesInitial52Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial52

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 32587562101 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 32587562101 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 32482881336 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 65070443437 :=
  @joinLow rowCost 1152 0 64 64 32587562101 32482881336 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 29550637515 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 94621080952 :=
  @joinLow rowCost 1152 0 128 64 65070443437 29550637515 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 29031095703 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 123652176655 :=
  @joinLow rowCost 1152 0 192 64 94621080952 29031095703 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial52
