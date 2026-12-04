import OppermannP2.HalfGreavesInitial48Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial48

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 32037258960 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 32037258960 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 31902386683 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 63939645643 :=
  @joinLow rowCost 1152 0 64 64 32037258960 31902386683 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 28993473990 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 92933119633 :=
  @joinLow rowCost 1152 0 128 64 63939645643 28993473990 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 28455092350 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 121388211983 :=
  @joinLow rowCost 1152 0 192 64 92933119633 28455092350 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial48
