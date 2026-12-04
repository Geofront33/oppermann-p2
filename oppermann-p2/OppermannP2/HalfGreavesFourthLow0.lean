import OppermannP2.HalfGreavesFourthData
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Fourth

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 33303994022 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 33303994022 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 33242286990 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 66546281012 :=
  @joinLow rowCost 1152 0 64 64 33303994022 33242286990 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 30283511629 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 96829792641 :=
  @joinLow rowCost 1152 0 128 64 66546281012 30283511629 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 29793448917 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 126623241558 :=
  @joinLow rowCost 1152 0 192 64 96829792641 29793448917 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Fourth
