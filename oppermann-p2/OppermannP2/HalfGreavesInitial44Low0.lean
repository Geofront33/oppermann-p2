import OppermannP2.HalfGreavesInitial44Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial44

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 31468145942 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 31468145942 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 31308523294 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 62776669236 :=
  @joinLow rowCost 1152 0 64 64 31468145942 31308523294 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 28429945487 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 91206614723 :=
  @joinLow rowCost 1152 0 128 64 62776669236 28429945487 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 27879556416 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 119086171139 :=
  @joinLow rowCost 1152 0 192 64 91206614723 27879556416 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial44
