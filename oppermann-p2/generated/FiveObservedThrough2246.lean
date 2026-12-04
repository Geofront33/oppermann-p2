import FiveObservedThrough2066
import FiveObservedChunk2114
import FiveObservedChunk2162
import FiveObservedChunk2210
import FiveObservedChunk2246

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedThrough2246

noncomputable def limits : ℕ → Limits := (splitLimits 2066 FiveObservedThrough2066.limits (splitLimits 2162 (splitLimits 2114 FiveObservedChunk2114.limits FiveObservedChunk2162.limits) (splitLimits 2210 FiveObservedChunk2210.limits FiveObservedChunk2246.limits)))

theorem segment : ObservedSegment limits 0 2246 FivePackedReplay.Through8.initial FivePackedReplay.Through2246.ending :=
  (ObservedSegment.join FiveObservedThrough2066.segment (ObservedSegment.join (ObservedSegment.join FiveObservedChunk2114.segment FiveObservedChunk2162.segment) (ObservedSegment.join FiveObservedChunk2210.segment FiveObservedChunk2246.segment)))

theorem prefix_limits_eq (i : ℕ) (early : i < 2066) : limits i = FiveObservedThrough2066.limits i := by
  simp only [limits, splitLimits, ite_eq_left early]


end FiveObservedThrough2246
