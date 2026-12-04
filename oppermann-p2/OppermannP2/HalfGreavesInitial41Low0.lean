import OppermannP2.HalfGreavesInitial41Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial41

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 31091063930 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 31091063930 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 30922369525 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 62013433455 :=
  @joinLow rowCost 1152 0 64 64 31091063930 30922369525 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 28071015100 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 90084448555 :=
  @joinLow rowCost 1152 0 128 64 62013433455 28071015100 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 27521367341 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 117605815896 :=
  @joinLow rowCost 1152 0 192 64 90084448555 27521367341 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial41
