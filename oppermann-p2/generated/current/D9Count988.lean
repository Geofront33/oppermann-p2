import D9Unified988
import NearMarkedTile988

namespace OppermannP2.D9Count988

open Finset Real TentTailCount
open LegendreP2.FullScore (Cell)
open LegendreP2.DyadicPrimeMass (Theta4)
open TailHeight (height2)
open D9Ray1077Assembly (radiusVolume)
open D9SplitChart (main_boxes_covered)
open D9DiagonalTails988 (nearBoxes)
open CompleteComparisonPayment (comparisonFee)
open NearScalarNormalized988 (nearDecay nearDecay_nonneg nearDecay_le_one)
open scoped Classical

noncomputable section

theorem near_budget_with_decay {n A B : ℕ} (height : 988 ≤ height2 n) :
    D9Unified988.NearBudgetWith n A B (0.00908*nearDecay (height2 n)) := by
  intro _ large rad volume terminal choices
  have Lmin := NearMarkedTileGeometry988.log_one height
  have bounds (k : Cell) (hk : k ∈ nearBoxes n terminal) :=
    OccupiedBoxGeometry.box_bounds_at Lmin (show (0.442 : ℝ) ≤ 0.467 by norm_num)
      choices (main_boxes_covered (mem_filter.mp hk).1)
  have price := NearMarkedTile988.paid_near_with_decay (nearBoxes n terminal) height rad volume
    (fun k hk => ⟨(mem_filter.mp hk).2.1, (bounds k hk).1⟩)
    (fun k hk => ⟨(mem_filter.mp hk).2.2, (bounds k hk).2.2⟩) large choices
  change comparisonFee n * (halfRadius (B-A) : ℝ) *
    (∑ k ∈ nearBoxes n terminal,
      NearDiagonalFromTiles988.actualDiagonal n terminal (halfRadius (B-A) : ℝ) k) ≤ _
  simpa only [comparisonFee, radiusVolume, mul_sum, mul_assoc, mul_left_comm] using price

theorem near_budget {n A B : ℕ} (height : 988 ≤ height2 n) :
    D9Unified988.NearBudget n A B := by
  intro wide large rad volume terminal choices
  refine (near_budget_with_decay height wide large rad volume terminal choices).trans ?_
  have volumeNonneg : 0 ≤ radiusVolume n A B :=
    mul_nonneg (Nat.cast_nonneg _) (Volume.sieveVolume_pos _).le
  apply mul_le_mul_of_nonneg_right _ volumeNonneg
  exact (mul_le_of_le_one_right (by norm_num) (nearDecay_le_one height)).trans (by norm_num)

def density (h : ℝ) : ℝ := 0.02293-0.02243*nearDecay h

theorem density_floor {h : ℝ} (height : 988 ≤ h) : 0.0005 ≤ density h := by
  unfold density
  linarith only [nearDecay_le_one height]

/-- The same square-root window count, with its dependence on the
height kept in the lower density. -/
theorem count_with_density {n A B : ℕ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    density (height2 n)*((B-A:ℕ):ℝ)/logReference n <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) := by
  let d := density (height2 n)
  have positive : 0 < d := (by norm_num : (0 : ℝ) < 0.0005).trans_le (density_floor height)
  have words := D9Unified988.count_with_near_margin (divisor:=1/d) theta hn ha hab hb height length
    (near_budget_with_decay height) (by
      rw [show (112/125:ℝ)/(1/d)=(112/125:ℝ)*d by field_simp]
      unfold d density
      nlinarith only [nearDecay_nonneg (height2 n)]) (by
      linarith only [nearDecay_le_one height])
  have rescale : ((B-A:ℕ):ℝ)/((1/d)*logReference n) =
      d*((B-A:ℕ):ℝ)/logReference n := by
    simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
    ring
  rwa [rescale] at words

/-- An explicit lower density for rough squarefree almost primes, with
the prime-mass estimate discharged. -/
theorem count_with_density_unconditional {n A B : ℕ}
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    density (height2 n)*((B-A:ℕ):ℝ)/logReference n <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  count_with_density CompactThetaCount.theta4 hn ha hab hb height length

/-- The same rough semiprime counting estimate on every admissible short window at height 988 or higher. -/
theorem count {n A B : ℕ} (theta : Theta4)
    (hn : 2 ≤ n) (ha : n^2 ≤ A) (hab : A < B) (hb : B ≤ n^2+2*n)
    (height : 988 ≤ height2 n) (length : 0.99*sqrt (reference n) ≤ ((B-A:ℕ):ℝ)) :
    ((B-A:ℕ):ℝ)/(12000*logReference n) <
      (((Ioo A B).filter (fun m => IsP2 m ∧ ∀ p : ℕ, p.Prime → p ∣ m → cutoff n ≤ p)).card:ℝ) :=
  D9Unified988.count_from_near theta hn ha hab hb height length (near_budget height)

theorem holdsAt {n : ℕ} (lo : Nat.sqrt (2^988) ≤ n) : HoldsAt n :=
  D9Unified988.holdsAt_from_near (fun h => near_budget h) lo

theorem holdsAt_on_height {n : ℕ} (height : 2^988 ≤ n^2+2*n) : HoldsAt n :=
  D9Unified988.holdsAt_on_height_from_near (fun h => near_budget h) height

#print axioms near_budget
#print axioms count_with_density_unconditional
#print axioms count
#print axioms holdsAt_on_height

end
end OppermannP2.D9Count988
