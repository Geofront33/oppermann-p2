import OppermannP2.HalfGreavesInitial46Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial46

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 31750266925 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 31750266925 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 31601871106 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 63352138031 :=
  @joinLow rowCost 1152 0 64 64 31750266925 31601871106 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 28707249202 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 92059387233 :=
  @joinLow rowCost 1152 0 128 64 63352138031 28707249202 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 28161581950 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 120220969183 :=
  @joinLow rowCost 1152 0 192 64 92059387233 28161581950 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial46
