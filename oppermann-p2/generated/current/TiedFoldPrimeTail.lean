import OppermannP2.Analytic.ExplicitPrimeEstimates
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Convert one reciprocal-prime error bound at the cutoff into every
higher reciprocal-power tail through finite Abel summation. -/

namespace OppermannP2.TiedFoldPrimeTail

open Finset Real MeasureTheory
open LegendreP2.Cutpoints (term cumulative)
open LegendreP2.DusartReduction (D)
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (reciprocalRadius reciprocal_difference)
open private integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates
open private cumulative_mono from LegendreP2.Cutpoints

noncomputable section

private def harmonicSince (A : ℕ) (t : ℝ) : ℝ := cumulative ⌊t⌋₊ - cumulative A

private def majorant (A : ℕ) (t : ℝ) : ℝ :=
  reciprocalRadius (log A) + (log t - log A)/log A

private theorem harmonic_le_majorant (theta : Theta4) {A : ℕ} (large : 2 ≤ A)
    (logLarge : 4 ≤ log (A:ℝ)) {t : ℝ} (above : (A:ℝ) ≤ t) :
    harmonicSince A t ≤ majorant A t := by
  have A2 : (2:ℝ) ≤ A := by exact_mod_cast large
  have Apos : (0:ℝ) < A := by linarith only [A2]
  have logPos : 0 < log (A:ℝ) := by linarith only [logLarge]
  have logT : 0 < log t := logPos.trans_le (log_le_log Apos above)
  have diff := (abs_le.mp (reciprocal_difference theta A2 logLarge above)).2
  unfold D at diff
  rw [Nat.floor_natCast] at diff
  have slope := log_le_sub_one_of_pos (div_pos logT logPos)
  rw [log_div logT.ne' logPos.ne', ← div_self logPos.ne', ← sub_div] at slope
  unfold harmonicSince majorant
  linarith only [diff,slope]

private def powerWeight (d t : ℝ) : ℝ := t ^ (-d)
private def powerKernel (d t : ℝ) : ℝ := d * t ^ (-d - 1)

private def antiderivative (A : ℕ) (d t : ℝ) : ℝ :=
  -(powerWeight d t * (majorant A t + 1/(d*log A)))

private theorem weight_deriv (d : ℝ) {t : ℝ} (positive : 0 < t) :
    HasDerivAt (powerWeight d) (-powerKernel d t) t := by
  unfold powerWeight
  simpa only [powerKernel,neg_mul] using
    (Real.hasDerivAt_rpow_const (p := -d) (Or.inl positive.ne'))

private theorem majorant_deriv (A : ℕ) {t : ℝ} (positive : 0 < t) :
    HasDerivAt (majorant A) (t⁻¹/log A) t := by
  unfold majorant
  exact (((hasDerivAt_log positive.ne').sub_const (log A)).div_const (log A)).const_add
    (reciprocalRadius (log A))

private theorem antiderivative_deriv {A : ℕ} {d t : ℝ} (dp : 0 < d) (tp : 0 < t)
    (logPos : 0 < log (A:ℝ)) :
    HasDerivAt (antiderivative A d) (powerKernel d t * majorant A t) t := by
  have deriv := ((weight_deriv d tp).mul ((majorant_deriv A tp).add_const (1/(d*log A)))).neg
  apply deriv.congr_deriv
  change -((-powerKernel d t)*(majorant A t + 1/(d*log A)) + powerWeight d t*(t⁻¹/log A)) = _
  unfold powerKernel powerWeight
  rw [Real.rpow_sub_one tp.ne']
  field_simp [tp.ne',dp.ne',logPos.ne']
  ring

private def termAbove (A p : ℕ) : ℝ := if A < p then term p else 0

private theorem cumulative_above {A : ℕ} {t : ℝ} (above : (A:ℝ) ≤ t) :
    (∑ p∈Icc 0 ⌊t⌋₊,termAbove A p) = harmonicSince A t := by
  have filt : (Icc 0 ⌊t⌋₊).filter (fun p => A < p) = Ioc A ⌊t⌋₊ := by
    ext p
    simp only [mem_filter,mem_Icc,mem_Ioc,Nat.zero_le,true_and]
    exact and_comm
  unfold termAbove harmonicSince
  rw [← sum_filter,filt]
  have mass := LegendreP2.PrimeMass.bin_eq (l:=A) (r:=⌊t⌋₊) (Nat.le_floor above)
  rw [sum_filter] at mass
  exact mass

theorem prime_power_open_tail (theta : Theta4) {A B : ℕ} (large : 2 ≤ A)
    (logLarge : 4 ≤ log (A:ℝ)) (order : A ≤ B) {d : ℝ} (dp : 0 < d) :
    (∑ p ∈ (Ioc A B).filter Nat.Prime, (p:ℝ)^(-d-1)) ≤
      (A:ℝ)^(-d) * (reciprocalRadius (log A) + 1/(d*log A)) := by
  let a : ℝ := A
  let b : ℝ := B
  have ab : a ≤ b := by
    dsimp only [a,b]
    exact_mod_cast order
  have a2 : 2 ≤ a := by
    dsimp only [a]
    exact_mod_cast large
  have ap : 0 < a := by linarith only [a2]
  have logPos : 0 < log a := by linarith only [logLarge]
  have atPos (t : ℝ) (ht : t ∈ Set.uIcc a b) : 0 < t :=
    ap.trans_le ((Set.uIcc_of_le ab) ▸ ht : t ∈ Set.Icc a b).1
  have kernelC : ContinuousOn (powerKernel d) (Set.uIcc a b) := by
    unfold powerKernel
    apply continuousOn_const.mul
    exact continuousOn_id.rpow_const (fun t ht => Or.inl (atPos t ht).ne')
  have majorC : ContinuousOn (majorant A) (Set.uIcc a b) := by
    unfold majorant
    exact continuousOn_const.add
      (((continuousOn_log.mono fun t ht => (atPos t ht).ne').sub continuousOn_const).div_const _)
  have weightInt : IntegrableOn (deriv (powerWeight d)) (Set.Icc a b) := by
    rw [← Set.uIcc_of_le ab]
    exact (kernelC.neg.congr fun t ht => (weight_deriv d (atPos t ht)).deriv).integrableOn_Icc
  have abel := sum_mul_eq_sub_sub_integral_mul (termAbove A) ap.le ab
    (fun t ht => (weight_deriv d (ap.trans_le ht.1)).differentiableAt) weightInt
  rw [← intervalIntegral.integral_of_le ab] at abel
  rw [cumulative_above (A := A) (le_refl a),cumulative_above (A := A) ab] at abel
  have read : (∫ t in a..b, deriv (powerWeight d) t * ∑ p∈Icc 0 ⌊t⌋₊,termAbove A p) =
      -(∫ t in a..b,powerKernel d t * harmonicSince A t) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro t ht
    change deriv (powerWeight d) t * _ = -(_ * _)
    rw [(weight_deriv d (atPos t ht)).deriv, neg_mul,
      cumulative_above (((Set.uIcc_of_le ab) ▸ ht : t ∈ Set.Icc a b).1)]
  have leftEmpty : harmonicSince A a = 0 := by simp [harmonicSince,a]
  rw [read,leftEmpty,mul_zero,sub_zero,sub_neg_eq_add] at abel
  simp only [a,b,Nat.floor_natCast] at abel
  have weightTerms : (∑ p ∈ (Ioc A B).filter Nat.Prime, (p:ℝ)^(-d-1)) =
      ∑ p∈Ioc A B, powerWeight d p * termAbove A p := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p hp
    by_cases prime : p.Prime
    · have hp0 : (0:ℝ) < p := by exact_mod_cast prime.pos
      simp only [prime, ite_true, powerWeight, termAbove, (mem_Ioc.mp hp).1, term]
      rw [Real.rpow_sub_one hp0.ne', div_eq_mul_inv, one_div]
    · simp [prime,termAbove,term]
  have harmonicMono : Monotone (harmonicSince A) := fun _ _ h =>
    sub_le_sub_right (cumulative_mono (Nat.floor_mono h)) _
  have integrable : IntervalIntegrable (fun t => powerKernel d t * harmonicSince A t) volume a b := by
    simpa only [mul_comm] using harmonicMono.intervalIntegrable.continuousOn_mul kernelC
  have majorI : IntervalIntegrable (fun t => powerKernel d t * majorant A t) volume a b :=
    (kernelC.mul majorC).intervalIntegrable
  have intBound := intervalIntegral.integral_mono_on ab integrable majorI (fun t ht =>
    mul_le_mul_of_nonneg_left (harmonic_le_majorant theta large logLarge ht.1)
      (mul_nonneg dp.le (Real.rpow_nonneg (ap.trans_le ht.1).le _)))
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := antiderivative A d)
    (f' := fun t => powerKernel d t * majorant A t) (fun t ht => antiderivative_deriv dp (atPos t ht) logPos) majorI
  rw [integral] at intBound
  have rightBound := mul_le_mul_of_nonneg_left (harmonic_le_majorant theta large logLarge ab)
    (show 0 ≤ powerWeight d b from Real.rpow_nonneg (ap.trans_le ab).le _)
  have nonneg : 0 ≤ powerWeight d b*(1/(d*log a)) := by
    exact mul_nonneg (Real.rpow_nonneg (ap.trans_le ab).le _) (by positivity)
  rw [weightTerms,abel]
  change powerWeight d b * harmonicSince A b + _ ≤ _
  dsimp only [antiderivative] at intBound
  have endpoint : majorant A a = reciprocalRadius (log (A:ℝ)) := by simp [majorant,a]
  rw [endpoint] at intBound
  change _ ≤ powerWeight d a * (reciprocalRadius (log (A:ℝ)) + 1/(d*log (A:ℝ)))
  nlinarith only [intBound,rightBound,nonneg]

theorem prime_power_finset_tail (theta : Theta4) {A : ℕ} (large : 2 ≤ A)
    (logLarge : 4 ≤ log (A:ℝ)) {d : ℝ} (dp : 0 < d) (S : Finset ℕ)
    (above : ∀ p∈S,p.Prime ∧ A < p) :
    (∑ p∈S, (p:ℝ)^(-d-1)) ≤ (A:ℝ)^(-d)*(reciprocalRadius (log A) + 1/(d*log A)) := by
  let B := max A (S.sup id)
  have sub : S ⊆ (Ioc A B).filter Nat.Prime := fun p hp => mem_filter.mpr
    ⟨mem_Ioc.mpr ⟨(above p hp).2,(le_sup (f:=id) hp).trans (le_max_right _ _)⟩,(above p hp).1⟩
  exact (sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity).trans
    (prime_power_open_tail theta large logLarge (le_max_left _ _) dp)

private theorem prime_power_tail_at_65536 (theta : Theta4) {d : ℝ} (dp : 0 < d) (S : Finset ℕ)
    (above : ∀ p∈S,p.Prime ∧ 65536 ≤ p) :
    (∑ p∈S, (p:ℝ)^(-d-1)) ≤
      (2:ℝ)^(-(16*d))*(reciprocalRadius 11.09024 + 1/(d*11.09024)) := by
  have logLower : (11.09024:ℝ) ≤ log (65536:ℝ) := by
    rw [show (65536:ℝ)=2^16 by norm_num,Real.log_pow]
    linarith only [Real.log_two_gt_d9]
  have logLarge : 4 ≤ log ((65536:ℕ):ℝ) :=
    (by norm_num : (4:ℝ) ≤ 11.09024).trans (by simpa only [Nat.cast_ofNat] using logLower)
  have composite : ¬ (65536:ℕ).Prime := fun prime =>
    (by decide : (2:ℕ) ≠ 65536) ((Nat.dvd_prime_two_le prime (by decide)).mp ⟨32768,by decide⟩)
  have bound := prime_power_finset_tail theta (A:=65536) (by decide) logLarge dp S
    (fun p hp => ⟨(above p hp).1, lt_of_le_of_ne (above p hp).2 (fun eq =>
      composite (eq.symm ▸ (above p hp).1))⟩)
  have rad := ExplicitPrimeEstimates.reciprocalRadius_antitone (by norm_num : (0:ℝ)<11.09024) logLower
  have inv : 1/(d*log (65536:ℝ)) ≤ 1/(d*11.09024) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left logLower dp.le)
  have scale : ((65536:ℕ):ℝ)^(-d) = (2:ℝ)^(-(16*d)) := by
    have eq : ((65536:ℕ):ℝ) = (2:ℝ)^16 := by norm_num
    rw [eq, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    push_cast
    ring
  rw [scale] at bound
  exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add rad inv) (by positivity))

theorem prime_tail_three_halves (theta : Theta4) (S : Finset ℕ)
    (above : ∀ p∈S,p.Prime ∧ 65536 ≤ p) :
    (∑ p∈S,(p:ℝ)^(-(3/2):ℝ)) ≤ 0.0007186 := by
  have bound := prime_power_tail_at_65536 theta (d:=1/2) (by norm_num) S above
  rw [show (-(1/2)-1:ℝ) = -(3/2) by norm_num, show (-(16*(1/2)):ℝ)=-(8:ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at bound
  rw [show (8:ℝ)=(8:ℕ) by norm_num, Real.rpow_natCast] at bound
  exact bound.trans (by norm_num [reciprocalRadius, integralRadius])

theorem prime_tail_nine_quarters (theta : Theta4) (S : Finset ℕ)
    (above : ∀ p∈S,p.Prime ∧ 65536 ≤ p) :
    (∑ p∈S,(p:ℝ)^(-(9/4):ℝ)) ≤ 0.0000000723 := by
  have bound := prime_power_tail_at_65536 theta (d:=5/4) (by norm_num) S above
  rw [show (-(5/4)-1:ℝ) = -(9/4) by norm_num, show (-(16*(5/4)):ℝ)=-(20:ℝ) by norm_num,
    Real.rpow_neg (by norm_num : (0:ℝ)≤2)] at bound
  rw [show (20:ℝ)=(20:ℕ) by norm_num, Real.rpow_natCast] at bound
  exact bound.trans (by norm_num [reciprocalRadius, integralRadius])

#print axioms prime_power_open_tail
#print axioms prime_power_finset_tail
#print axioms prime_tail_three_halves
#print axioms prime_tail_nine_quarters

end
end OppermannP2.TiedFoldPrimeTail
