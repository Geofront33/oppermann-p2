import OppermannP2.FiniteTerminalHard.Through1664

/-! The shared half-tent hard sieve at the exact cutoff of the five-column band. -/

namespace OppermannP2.HalfTerminalFive

open LegendreP2 LegendreP2.FiniteSieve
open Greaves.First (prior)
open HalfTerminalQuadratic.HardReplay

set_option maxRecDepth 40000

theorem exact_cutoff : prior 1664 = (8192:ℕ).primesBelow := by
  have endpoint : Cutpoints.edge 1664 = (8192:ℝ) := by
    norm_num [Cutpoints.edge, show (1664:ℝ)/128=(13:ℕ) by norm_num, Real.rpow_natCast]
  unfold prior
  change (⌈Cutpoints.edge (1664:ℝ)⌉₊).primesBelow = _
  rw [endpoint, show (8192:ℝ)=(8192:ℕ) by norm_num, Nat.ceil_natCast]

theorem half_window_hard {n A lower upper : ℕ}
    (large : 2^60 ≤ n) (fit : lower ≤ 33536) (limits : InFiniteScore lower upper n) :
    Sound n A lower ((8192:ℕ).primesBelow) Through1664.output := by
  rw [← exact_cutoff]
  exact scan_sound (by decide : 448+1216 ≤ 2816)
    (seed_sound large fit limits packedSeed_agrees) Through1664.complete

theorem half_window_hard_of_width_score {n A lower : ℕ}
    (fit : lower ≤ 33536) (room : 2^lower ≤ (2 * halfRadius n)^128) :
    Sound n A lower ((8192:ℕ).primesBelow) Through1664.output := by
  rw [← exact_cutoff]
  exact scan_sound (by decide : 448+1216 ≤ 2816)
    (seed_sound_of_width_score fit room packedSeed_agrees) Through1664.complete

#print axioms exact_cutoff
#print axioms half_window_hard
#print axioms half_window_hard_of_width_score

end OppermannP2.HalfTerminalFive
