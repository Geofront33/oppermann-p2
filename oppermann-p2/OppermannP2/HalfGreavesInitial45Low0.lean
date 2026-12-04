import OppermannP2.HalfGreavesInitial45Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial45

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 31607760860 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 31607760860 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 31453378863 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 63061139723 :=
  @joinLow rowCost 1152 0 64 64 31607760860 31453378863 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 28566559390 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 91627699113 :=
  @joinLow rowCost 1152 0 128 64 63061139723 28566559390 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 28018136952 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 119645836065 :=
  @joinLow rowCost 1152 0 192 64 91627699113 28018136952 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial45
