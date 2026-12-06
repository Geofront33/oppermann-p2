import OppermannP2.Analytic.ScoreSieveHarmonic
import OppermannP2.Analytic.ScoreSieveLevels
import OppermannP2.Analytic.ScoreSieveMarkedIntegralMass
import LegendreP2.NestedConstant

/-! The physical odd sieve levels give a single normalized harmonic
main term on the entire height ray. -/

namespace OppermannP2.ScoreSieveMain

open Finset Real LegendreP2
open NestedLayers NestedBJS ScoreSieveAverage EulerScoreLaw ScoreSieveFirstLayer
open NestedAssembly (c₀)
open TentTailCount ScoreSieveLevels ScoreSieveHarmonic
open ScoreSieveMarked (ordinaryHeight grossHeight spatialHeight lastHeight richert)

noncomputable section

private theorem upper_antitone_positive {a b : ℝ} (ha : 0 < a) (ab : a ≤ b) :
    ordinaryUpper b ≤ ordinaryUpper a := by
  by_cases large : 1 ≤ a
  · exact normalized_sieve.1.upper_antitone (Set.mem_Ici.mpr large)
      (Set.mem_Ici.mpr (large.trans ab)) ab
  have small := (lt_of_not_ge large).le
  rw [normalized_sieve.1.upper_initial a ha (small.trans (by norm_num))]
  have cp : 0 ≤ c₀ := by unfold c₀; positivity
  by_cases clip : b ≤ 1
  · rw [normalized_sieve.1.upper_initial b (ha.trans_le ab) (clip.trans (by norm_num))]
    exact div_le_div_of_nonneg_left cp ha ab
  have h : ordinaryUpper b ≤ ordinaryUpper 1 :=
    normalized_sieve.1.upper_antitone (by simp) (Set.mem_Ici.mpr (by linarith)) (by linarith)
  rw [normalized_sieve.1.upper_initial 1 (by norm_num) (by norm_num)] at h
  exact h.trans (div_le_div_of_nonneg_left cp ha small)

private theorem upper_price {r s : ℝ} (rp : 0 < r) (rhi : r ≤ 3.5) (order : ratio*r ≤ s) :
    ordinaryUpper s ≤ c₀*(1+(max 0 (r-3))^2/4)/(ratio*r) := by
  have lo : 0 < ratio*r := by positivity
  apply (upper_antitone_positive lo order).trans
  have cp : 0 ≤ c₀ := by unfold c₀; positivity
  have shrink : ratio*r ≤ r := by norm_num; linarith only [rp]
  by_cases one : 1 ≤ ratio*r
  · have model := upper_envelope normalized_sieve.1 one
    have limit : ¬ 3.5 < ratio*r := not_lt_of_ge (shrink.trans rhi)
    rw [upperFunction, ite_eq_right limit] at model
    apply model.trans
    apply div_le_div_of_nonneg_right _ lo.le
    apply mul_le_mul_of_nonneg_left _ cp
    have sq := pow_le_pow_left₀ (le_max_left 0 (ratio*r-3))
      (max_le_max le_rfl (sub_le_sub_right shrink 3)) 2
    linarith only [sq]
  · rw [normalized_sieve.1.upper_initial _ lo (by linarith [lt_of_not_ge one])]
    apply div_le_div_of_nonneg_right _ lo.le
    nlinarith only [mul_nonneg cp (sq_nonneg (max 0 (r-3)))]

def mean (z : ℝ) (level : ℕ) (checked : Bool) : ℝ :=
  let ps := primesBelow z
  soft law charge weight level checked ps / density weight ps

def markCharge (L : ℝ) (p : ℕ) : ℝ := (1-richert*(log p/L))/p

def normalizedMain (n : ℕ) (P : Finset ℕ) : ℝ :=
  let L := logReference n
  let z := cutoff n
  0.896 * mean z (base L) false - ∑ p ∈ P, markCharge L p * mean z (marked L p) true

theorem normalized_main {n : ℕ} (theta : DyadicPrimeMass.Theta4) (height : 1430 ≤ logReference n)
    (P : Finset ℕ) (markedRange : ∀ p ∈ P, p.Prime ∧ cutoff n ≤ (p:ℝ) ∧
      (p:ℝ) ≤ exp (lastHeight * logReference n)) :
    0.0087 < normalizedMain n P := by
  let L := logReference n
  let z := cutoff n
  let s₀ := ratio*(grossHeight/ordinaryHeight)
  have lp : 0 < L := by linarith only [height]
  have hz : 3 ≤ z := by
    have e : (3:ℝ) ≤ ordinaryHeight*L+1 := by norm_num at height ⊢; linarith only [height]
    exact e.trans (add_one_le_exp _)
  have primes := primesBelow_spec z
  have baseLarge : 13 ≤ grossHeight*L := by norm_num at height ⊢; linarith only [height]
  have basePos : 0 < base L := level_positive baseLarge
  have baseParameter := parameter theta height baseLarge
  rw [show grossHeight*L/(ordinaryHeight*L) = grossHeight/ordinaryHeight by field_simp] at baseParameter
  have ordinary : c₀*log (s₀-1)/s₀ ≤ mean z (base L) false := by
    have two : (2:ℝ) ≤ s₀ := by norm_num [s₀]
    exact (lower_envelope normalized_sieve.1 two).trans (lower_mass hz primes basePos two baseParameter)
  have marks : (∑ p ∈ P, markCharge L p * mean z (marked L p) true) ≤
      (c₀/ratio) * ∑ p ∈ P, ScoreSieveMarked.weight (log p/L) / p := by
    rw [mul_sum]
    apply sum_le_sum
    intro p hp
    obtain ⟨prime, lo, hi⟩ := markedRange p hp
    let t := log p/L
    have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
    have limits : ordinaryHeight ≤ t ∧ t ≤ lastHeight := by
      constructor
      · apply (le_div_iff₀ lp).mpr
        simpa only [log_exp] using log_le_log (exp_pos (ordinaryHeight*L)) lo
      · apply (div_le_iff₀ lp).mpr
        simpa only [log_exp] using log_le_log pp hi
    obtain ⟨capLarge, powerPos, powerUpper⟩ := marked_exponent_bounds height limits.1 limits.2
    have parameter' := parameter theta height capLarge
    rw [show markedExponent t*L/(ordinaryHeight*L) =
      markedExponent t/ordinaryHeight by field_simp] at parameter'
    have bound := (upper_mass hz primes (level_positive capLarge)).trans
      (upper_price powerPos powerUpper parameter')
    have q : 0 ≤ markCharge L p := by
      unfold markCharge
      apply div_nonneg _ pp.le
      norm_num at limits ⊢
      linarith only [limits.2]
    apply (mul_le_mul_of_nonneg_left bound q).trans_eq
    change markCharge L p *
        (c₀*(1+(max 0 (markedExponent t/ordinaryHeight-3))^2/4)/
          (ratio*(markedExponent t/ordinaryHeight))) =
      (c₀/ratio) * (ScoreSieveMarked.weight t/p)
    unfold markCharge ScoreSieveMarked.weight ScoreSieveMarked.level markedExponent
    change (1-richert*t)/p * _ = _
    ring
  have integral := ScoreSieveMarked.marked_prime_mass_lt theta height P markedRange
  have sharpened := ScoreSieveMarked.harmonic_margin_sharp
    (show 3.562 ≤ c₀ from NestedModel.gamma_lower) integral.le
  change 0.0087 < c₀*(0.896*log (s₀-1)/s₀ -
    (∑ p ∈ P, ScoreSieveMarked.weight (log p/L)/p)/ratio) at sharpened
  unfold normalizedMain
  exact sharpened.trans_le ((le_of_eq (by ring : c₀*(0.896*log (s₀-1)/s₀ -
    (∑ p ∈ P, ScoreSieveMarked.weight (log p/L)/p)/ratio) =
    0.896*(c₀*log (s₀-1)/s₀) - (c₀/ratio)*
      (∑ p ∈ P, ScoreSieveMarked.weight (log p/L)/p))).trans
    (sub_le_sub (mul_le_mul_of_nonneg_left ordinary (by norm_num)) marks))

#print axioms normalized_main

end
end OppermannP2.ScoreSieveMain
