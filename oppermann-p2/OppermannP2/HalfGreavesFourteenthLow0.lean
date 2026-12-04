import OppermannP2.HalfGreavesFourteenthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Fourteenth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19463876939 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19463876939 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18710798018 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 38174674957 :=
  @joinLow rowCost 1536 0 64 64 19463876939 18710798018 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17880822023 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 56055496980 :=
  @joinLow rowCost 1536 0 128 64 38174674957 17880822023 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17358528370 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 73414025350 :=
  @joinLow rowCost 1536 0 192 64 56055496980 17358528370 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Fourteenth
