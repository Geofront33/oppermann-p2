import OppermannP2.HalfGreavesInitial53Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial53

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 32716523793 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 32716523793 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 32619415949 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 65335939742 :=
  @joinLow rowCost 1152 0 64 64 32716523793 32619415949 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 29682223112 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 95018162854 :=
  @joinLow rowCost 1152 0 128 64 65335939742 29682223112 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 29167758392 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 124185921246 :=
  @joinLow rowCost 1152 0 192 64 95018162854 29167758392 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial53
