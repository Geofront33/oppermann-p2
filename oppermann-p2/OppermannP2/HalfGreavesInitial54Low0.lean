import OppermannP2.HalfGreavesInitial54Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial54

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 32841622020 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 32841622020 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 32751951267 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 65593573287 :=
  @joinLow rowCost 1152 0 64 64 32841622020 32751951267 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 29810055822 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 95403629109 :=
  @joinLow rowCost 1152 0 128 64 65593573287 29810055822 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 29300646937 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 124704276046 :=
  @joinLow rowCost 1152 0 192 64 95403629109 29300646937 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial54
