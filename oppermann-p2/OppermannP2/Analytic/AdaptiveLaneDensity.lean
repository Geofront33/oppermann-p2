import OppermannP2.Analytic.AdaptiveWindow
import OppermannP2.Analytic.AdaptiveWords
import OppermannP2.Analytic.BrunBudget

/-! A certified ordinary support word at any level bounds a binary
modulus box in either direction. -/

namespace OppermannP2.AdaptiveLaneDensity

open Finset Real LegendreP2
open BlockSieve (divisor)
open AdaptiveSupport (Brackets profileWeight)
open AdaptiveWindow (moduli)

def bin (support : Finset (Finset ℕ)) (r : ℕ) : Finset ℕ :=
  (moduli support).filter (fun d => d.log2 = r)

theorem of_profile {P : Finset ℕ} {rows : Bool → ℕ → Finset (Finset ℕ)}
    (primes : ∀ p ∈ P, p.Prime) (brackets : Brackets P rows) (b : Bool)
    {j B k : ℕ} (hk : k ≤ B) (level : j ≤ 4*B) (word : ℕ)
    (certified : profileWeight (fun p => (p:ℝ)⁻¹) (DeficitSupport.slackPrice 0 k) j (rows b j) ≤
      AdaptiveWords.profileValue word) :
    ((bin (rows b j) (B-k)).card:ℝ) ≤ BrunBudget.value word * ((2^(B-k):ℕ):ℝ) := by
  let support := rows b j
  let D := bin support (B-k)
  have prime (S : Finset ℕ) (hs : S ∈ support) (p : ℕ) (hp : p ∈ S) : p.Prime :=
    primes p ((brackets.supported b j S hs).1 hp)
  have score (S : Finset ℕ) (hs : S ∈ support) :
      ∑ p ∈ S, CompletePrimes.score p ≤ j := (brackets.supported b j S hs).2
  have sub : D ⊆ support.image divisor := fun _ h => (mem_filter.mp h).1
  have box (d : ℕ) (hd : d ∈ D) : 2^(B-k) ≤ d ∧ d < 2^(B-k+1) := by
    have log : d.log2 = B-k := (mem_filter.mp hd).2
    have positive : 0 < d := by
      obtain ⟨S, hs, rfl⟩ := mem_image.mp (sub hd)
      exact Finset.prod_pos (fun p hp => (prime S hs p hp).pos)
    exact ⟨log ▸ Nat.log2_self_le positive.ne_zero,
      log ▸ (Nat.log2_lt positive.ne_zero).mp (Nat.lt_succ_self _)⟩
  have compared := AdaptiveWords.densityWord_sound hk level (μ := 0) le_rfl prime score D sub box word
    (by simpa only [neg_zero, zero_mul, rpow_zero, mul_one] using certified)
  have reduced : (D.card:ℝ)/(2:ℝ)^(B-k:ℕ) ≤ AdaptiveWords.profileValue word := by
    simpa only [mul_zero, zero_mul, rpow_zero, one_mul] using compared
  have scaled := (div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^(B-k:ℕ))).mp reduced
  simpa only [D, support, AdaptiveWords.profileValue, BrunBudget.value, BrunBudget.unit,
    Nat.cast_pow, Nat.cast_ofNat] using scaled

end OppermannP2.AdaptiveLaneDensity
