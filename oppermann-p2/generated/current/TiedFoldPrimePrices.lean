import TiedFoldExpGridReciprocal
import TiedFoldPrimeTail

/-! The exact fixed-grid scan below 65536 and one Abel bound above it
give global prime prices, independently of the height and box. -/

namespace OppermannP2.ScoreSieveCoprime

open Finset
open ExpGrid (limit massScale finite_mass32 finite_mass94)
open LegendreP2.DyadicPrimeMass (Theta4)
open TiedFoldPrimeTail (prime_tail_three_halves prime_tail_nine_quarters)

theorem tied_prime_price32 (theta : Theta4) (S : Finset ℕ) (support : ∀ p∈S,TiedPrime p) :
    (∑ p∈S,(p:ℝ)^(-(3/2):ℝ)) ≤ 0.001508267 := by
  classical
  rw [← sum_filter_add_sum_filter_not S (fun p : ℕ => p < limit)]
  have low := finite_mass32 (S:=S.filter (fun p => p < limit)) (fun p hp =>
    ⟨support p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  have high := prime_tail_three_halves theta (S.filter (fun p => ¬p < limit)) (fun p hp =>
    ⟨(support p (mem_filter.mp hp).1).2.1, Nat.le_of_not_gt (mem_filter.mp hp).2⟩)
  exact (add_le_add low high).trans (by norm_num [massScale])

theorem tied_prime_price94 (theta : Theta4) (S : Finset ℕ) (support : ∀ p∈S,TiedPrime p) :
    (∑ p∈S,(p:ℝ)^(-(9/4):ℝ)) ≤ 0.00000056581 := by
  classical
  rw [← sum_filter_add_sum_filter_not S (fun p : ℕ => p < limit)]
  have low := finite_mass94 (S:=S.filter (fun p => p < limit)) (fun p hp =>
    ⟨support p (mem_filter.mp hp).1, (mem_filter.mp hp).2⟩)
  have high := prime_tail_nine_quarters theta (S.filter (fun p => ¬p < limit)) (fun p hp =>
    ⟨(support p (mem_filter.mp hp).1).2.1, Nat.le_of_not_gt (mem_filter.mp hp).2⟩)
  exact (add_le_add low high).trans (by norm_num [massScale])

#print axioms tied_prime_price32
#print axioms tied_prime_price94

end OppermannP2.ScoreSieveCoprime
