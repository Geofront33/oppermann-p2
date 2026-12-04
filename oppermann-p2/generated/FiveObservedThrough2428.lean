import FiveObservedThrough2246
import FiveObservedChunk2294
import FiveObservedChunk2342
import FiveObservedChunk2390
import FiveObservedChunk2428

open OppermannP2 OppermannP2.HalfTerminalFive

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 200000000

namespace FiveObservedThrough2428

noncomputable def limits : ℕ → Limits := (splitLimits 2246 FiveObservedThrough2246.limits (splitLimits 2342 (splitLimits 2294 FiveObservedChunk2294.limits FiveObservedChunk2342.limits) (splitLimits 2390 FiveObservedChunk2390.limits FiveObservedChunk2428.limits)))

theorem segment : ObservedSegment limits 0 2428 FivePackedReplay.Through8.initial FivePackedReplay.Through2428.ending :=
  (ObservedSegment.join FiveObservedThrough2246.segment (ObservedSegment.join (ObservedSegment.join FiveObservedChunk2294.segment FiveObservedChunk2342.segment) (ObservedSegment.join FiveObservedChunk2390.segment FiveObservedChunk2428.segment)))

theorem prefix_limits_eq (i : ℕ) (early : i < 2246) : limits i = FiveObservedThrough2246.limits i := by
  simp only [limits, splitLimits, ite_eq_left early]


end FiveObservedThrough2428
