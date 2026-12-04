import OppermannP2.HalfGreavesEleventhData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Eleventh

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1536 0 64 = 19287289040 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1536 0 64 = 19287289040 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1536 64 64 = 18533906446 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1536 0 128 = 37821195486 :=
  @joinLow rowCost 1536 0 64 64 19287289040 18533906446 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1536 128 64 = 17704994259 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1536 0 192 = 55526189745 :=
  @joinLow rowCost 1536 0 128 64 37821195486 17704994259 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1536 192 64 = 17181280006 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1536 0 256 = 72707469751 :=
  @joinLow rowCost 1536 0 192 64 55526189745 17181280006 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Eleventh
