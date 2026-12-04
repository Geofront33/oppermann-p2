import OppermannP2.Analytic.AdaptivePairD6AggregatePrice

/-! Terminal modulus counts from a checked ordinary or deficit
support word, with the independent squarefree cap. -/

namespace OppermannP2.AdaptivePairD6Support

open Finset LegendreP2
open AdaptiveLaneDensity (bin)
open AdaptiveWindow (moduli)
open HalfTable (quarterPrefix)
open AdaptiveSupport (Brackets profileWeight)
open AdaptiveWords (profileValue)

noncomputable section

theorem squarefree_count {rows : Bool → ℕ → Finset (Finset ℕ)} {cut j r : ℕ}
    (brackets : Brackets (quarterPrefix cut) rows) (b : Bool) (rl : 15 ≤ r) :
    ((bin (rows b j) r).card:ℝ) ≤ 0.623*(2:ℝ)^r := by
  have positive (d : ℕ) (hd : d ∈ moduli (rows b j)) : 0 < d :=
    (AdaptivePairAxis.smooth_moduli brackets b j hd).1
  have inside : bin (rows b j) r ⊆ (Ico (2^r) (2*2^r)).filter Squarefree := by
    intro d hd
    apply mem_filter.mpr
    exact ⟨AdaptivePairDensity.box positive r hd,
      AdaptivePairDensity.squarefree brackets b (mem_filter.mp hd).1⟩
  have large : 32768 ≤ (2:ℕ)^r := by
    exact (by decide : 32768 ≤ (2:ℕ)^15).trans (Nat.pow_le_pow_right (by decide) rl)
  exact (Nat.cast_le.mpr (card_le_card inside)).trans
    (by simpa using DyadicSquarefree.squarefree_density large)

/-- An arbitrary certified profile can be clamped to the independently
checked squarefree density. -/
theorem clamp {rows : Bool → ℕ → Finset (Finset ℕ)} {cut j r : ℕ}
    (brackets : Brackets (quarterPrefix cut) rows) (b : Bool) (rl : 15 ≤ r)
    {u : ℝ} (count : ((bin (rows b j) r).card:ℝ) ≤ u*(2:ℝ)^r) :
    ((bin (rows b j) r).card:ℝ) ≤ min 0.623 u*(2:ℝ)^r := by
  rw [min_mul_of_nonneg _ _ (by positivity : 0 ≤ (2:ℝ)^r)]
  exact le_min (squarefree_count brackets b rl) count

/-- Terminal count from an ordinary, rounded profile. -/
theorem ordinary_count {rows : Bool → ℕ → Finset (Finset ℕ)} {cut j B k : ℕ}
    (brackets : Brackets (quarterPrefix cut) rows) (b : Bool) (hk : k ≤ B)
    (large : 15 ≤ B-k) (level : j ≤ 4*B) (w : ℕ)
    (certified : profileWeight (fun p => (p:ℝ)⁻¹) (DeficitSupport.slackPrice 0 k) j
      (rows b j) ≤ profileValue w) :
    ((bin (rows b j) (B-k)).card:ℝ) ≤ min 0.623 (BrunBudget.value w)*(2:ℝ)^(B-k:ℕ) := by
  have count := AdaptiveLaneDensity.of_profile
    (fun p hp => (HalfTable.mem_quarterPrefix.mp hp).1) brackets b hk level w certified
  exact clamp brackets b large (by simpa using count)

/-- Terminal count from either archived deficit rate, including the
exact left shift used to recover the unweighted support count. -/
theorem deficit_count {rows : Bool → ℕ → Finset (Finset ℕ)} {cut j B k : ℕ}
    (brackets : Brackets (quarterPrefix cut) rows) (strong b : Bool) (hk : k ≤ B)
    (large : 15 ≤ B-k) (level : j ≤ 4*B) (w : ℕ)
    (certified : profileWeight (AdaptiveMoments.weight strong)
      (DeficitSupport.slackPrice (AdaptiveProfileSeeds.rate strong) k) j
      (rows b j) ≤ profileValue w) :
    ((bin (rows b j) (B-k)).card:ℝ) ≤
      min 0.623 (BrunBudget.value (w <<< (AdaptiveMoments.degree strong*k)))*(2:ℝ)^(B-k:ℕ) := by
  have count := AdaptivePairDensity.deficit brackets strong b hk level w certified
  exact clamp brackets b large (by simpa using count)

end

end OppermannP2.AdaptivePairD6Support
