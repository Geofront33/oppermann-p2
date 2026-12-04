import OppermannP2.HalfGreavesInitial39Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial39

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 30909096058 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 30909096058 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 30742969508 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 61652065566 :=
  @joinLow rowCost 1152 0 64 64 30909096058 30742969508 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 27911723535 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 89563789101 :=
  @joinLow rowCost 1152 0 128 64 61652065566 27911723535 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 27371228349 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 116935017450 :=
  @joinLow rowCost 1152 0 192 64 89563789101 27371228349 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial39
