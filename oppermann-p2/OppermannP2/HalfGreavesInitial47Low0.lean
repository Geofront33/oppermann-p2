import OppermannP2.HalfGreavesInitial47Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial47

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 31893911924 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 31893911924 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 31752056113 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 63645968037 :=
  @joinLow rowCost 1152 0 64 64 31893911924 31752056113 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 28850072527 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 92496040564 :=
  @joinLow rowCost 1152 0 128 64 63645968037 28850072527 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 28307801959 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 120803842523 :=
  @joinLow rowCost 1152 0 192 64 92496040564 28307801959 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial47
