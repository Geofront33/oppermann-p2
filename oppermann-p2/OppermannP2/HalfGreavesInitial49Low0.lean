import OppermannP2.HalfGreavesInitial49Data
import OppermannP2.HalfGreavesReducedArithmetic

namespace OppermannP2.HalfGreaves.Reduced.Initial49

set_option Elab.async false
set_option maxRecDepth 20000
set_option exponentiation.threshold 100000


set_option maxHeartbeats 0 in
private theorem low0 : lowPart rowCost 1152 0 64 = 32179117149 := by decide +kernel

theorem throughLow64 : lowPart rowCost 1152 0 64 = 32179117149 :=
  low0

set_option maxHeartbeats 0 in
private theorem low64 : lowPart rowCost 1152 64 64 = 32051562323 := by decide +kernel

theorem throughLow128 : lowPart rowCost 1152 0 128 = 64230679472 :=
  @joinLow rowCost 1152 0 64 64 32179117149 32051562323 throughLow64 low64

set_option maxHeartbeats 0 in
private theorem low128 : lowPart rowCost 1152 128 64 = 29136177777 := by decide +kernel

theorem throughLow192 : lowPart rowCost 1152 0 192 = 93366857249 :=
  @joinLow rowCost 1152 0 128 64 64230679472 29136177777 throughLow128 low128

set_option maxHeartbeats 0 in
private theorem low192 : lowPart rowCost 1152 192 64 = 28602097271 := by decide +kernel

theorem throughLow256 : lowPart rowCost 1152 0 256 = 121968954520 :=
  @joinLow rowCost 1152 0 192 64 93366857249 28602097271 throughLow192 low192

end OppermannP2.HalfGreaves.Reduced.Initial49
