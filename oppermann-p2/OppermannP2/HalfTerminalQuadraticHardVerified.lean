import OppermannP2.FiniteTerminalHard.Through1600
import OppermannP2.HalfTerminalQuadraticHardBridge

/-! The actual hard cutoff and the first marked score in the physical half windows. -/

namespace OppermannP2.HalfTerminalQuadratic.HardReplay

open LegendreP2 LegendreP2.FiniteSieve
open Pilot (firstMarked firstMarkedPrimes)

set_option Elab.async false
set_option maxRecDepth 90000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000

theorem physical_hard {n A lower upper : ℕ}
    (large : 2^60 ≤ n) (fit : lower ≤ 33536) (row : InFiniteScore lower upper n) :
    Sound n A lower ((5793:ℕ).primesBelow) Through1600.output :=
  all_hard large fit row packedSeed_agrees Through1600.complete

noncomputable def base : Table := Simd.wordTable Simd.words Through1600.output

noncomputable def mark1601 : TerminalWords :=
  (TerminalWords.seed base).advance base true Grid.Q 0 0 4 firstMarked

theorem physical_mark1601 {n A lower upper : ℕ} {w : ℕ → ℝ}
    (large : 2^60 ≤ n) (fit : lower ≤ 33536) (row : InFiniteScore lower upper n)
    (weight : ∀ p∈firstMarkedPrimes, w p = (657:ℝ)) :
    mark1601.Sound Grid.Q n A lower 1601 false ((5793:ℕ).primesBelow) firstMarkedPrimes w :=
  first_marked_sound (physical_hard large fit row) weight

#print axioms physical_hard
#print axioms physical_mark1601

end OppermannP2.HalfTerminalQuadratic.HardReplay
