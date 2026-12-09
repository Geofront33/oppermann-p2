import NearActualPeelMass1000

/-! One algebraic majorant pays every leading-prime band. The
certificate only evaluates rational arithmetic in two band endpoints. -/

namespace OppermannP2.NearLeadingPrimeBand1000

open Finset Real LegendreP2
open LegendreP2.DusartReduction (D)
open OppermannP2.ExplicitPrimeEstimates (reciprocalRadius reciprocalRadius_antitone)
open private mass_inclusive integralRadius from OppermannP2.Analytic.ExplicitPrimeEstimates

noncomputable section

private theorem log_one_add_cubic {x : ℝ} (hx : 0 ≤ x) :
    log (1+x) ≤ x-x^2/2+x^3/3 := by
  let F (y : ℝ) := y-y^2/2+y^3/3-log (1+y)
  have derivF (y : ℝ) (hy : 0 ≤ y) : HasDerivAt F (y^3/(1+y)) y := by
    have d := hasDerivAt_id y
    have pos : 1+y ≠ 0 := by linarith
    apply (((d.sub ((d.pow 2).div_const 2)).add ((d.pow 3).div_const 3)).sub
      ((d.const_add 1).log pos)).congr_deriv
    simp only [id_eq]
    field_simp
    ring
  have mono : MonotoneOn F (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · intro y hy
      exact (derivF y hy).continuousAt.continuousWithinAt
    · intro y hy
      exact (derivF y (interior_subset hy)).differentiableAt.differentiableWithinAt
    · intro y hy
      have hy' : 0 ≤ y := interior_subset hy
      rw [(derivF y hy').deriv]
      exact div_nonneg (pow_nonneg hy' _) (by linarith only [hy'])
  have h := mono (Set.mem_Ici.mpr (le_refl 0)) (Set.mem_Ici.mpr hx) hx
  simp [F] at h
  linarith only [h]

theorem reciprocal_band_from_floor (P : Finset ℕ) {L L₀ lower upper : ℝ} {edge : ℕ}
    (L0 : 0 < L₀) (height : L₀ ≤ L) (ell : 0 < lower) (order : lower ≤ upper)
    (threshold : 4 ≤ lower*L₀) (cut : (edge:ℝ)*log 2 ≤ lower*L)
    (support : ∀ p ∈ P, p.Prime ∧ lower*L ≤ log (p : ℝ) ∧
      log (p : ℝ) ≤ upper*L) :
    let t₀ := lower*L₀
    let x := (upper-lower)/lower
    (∑ p ∈ P, 1/(p : ℝ)) ≤
      x-x^2/2+x^3/3 + 151.3/(4*t₀^4)+181.56/t₀^5+1/(2 : ℝ)^edge := by
  intro t₀ x
  let t := lower*L
  let u := upper*L
  have Lpos : 0 < L := L0.trans_le height
  have tp : 0 < t := mul_pos ell Lpos
  have tu : t ≤ u := mul_le_mul_of_nonneg_right order Lpos.le
  have up := tp.trans_le tu
  have h₀ : t₀ ≤ t := mul_le_mul_of_nonneg_left height ell.le
  have t40 : 4 ≤ t := threshold.trans h₀
  have powFloor : ((2^edge : ℕ) : ℝ) ≤ exp t := by
    apply (log_le_log_iff (by positivity) (exp_pos _)).mp
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,log_exp]
    exact cut
  have e2 : 2 ≤ exp t := by linarith only [Real.add_one_le_exp t, t40]
  have primeRange : ∀ p ∈ P, p.Prime ∧ exp t ≤ (p : ℝ) ∧ (p : ℝ) ≤ exp u := by
    intro p hp
    obtain ⟨prime,lo,hi⟩ := support p hp
    have ppos : (0 : ℝ) < p := Nat.cast_pos.mpr prime.pos
    exact ⟨prime,(le_log_iff_exp_le ppos).mp lo,(log_le_iff_le_exp ppos).mp hi⟩
  have mass := mass_inclusive P (exp_le_exp.mpr tu) (by positivity : 0 < (2^edge : ℕ)) powFloor primeRange
  have diff := (abs_le.mp (OppermannP2.ExplicitPrimeEstimates.reciprocal_difference
    CompactThetaCount.theta4 e2 (by simpa only [log_exp] using t40) (exp_le_exp.mpr tu))).2
  simp only [D,log_exp] at diff
  have estimate : Cutpoints.cumulative ⌊exp u⌋₊ - Cutpoints.cumulative ⌊exp t⌋₊ ≤
      log u-log t+reciprocalRadius t := by linarith only [diff]
  have radius := reciprocalRadius_antitone (by unfold t₀; positivity) h₀
  have radiusRead : reciprocalRadius t₀ = 151.3/(4*t₀^4)+181.56/t₀^5 := by
    unfold reciprocalRadius integralRadius
    ring
  have ratio : u/t = 1+x := by
    unfold u t x
    field_simp [ell.ne',Lpos.ne']
    ring
  have lp := log_one_add_cubic (div_nonneg (sub_nonneg.mpr order) ell.le)
  have logRead : log u-log t ≤ x-x^2/2+x^3/3 := by
    rw [← log_div up.ne' tp.ne',ratio]
    exact lp
  rw [radiusRead] at radius
  simp only [one_div, Nat.cast_pow,Nat.cast_ofNat] at mass ⊢
  linarith only [mass,estimate,radius,logRead]

theorem reciprocal_band (P : Finset ℕ) {h lower upper : ℝ}
    (height : 1000 ≤ h) (lower43 : 0.043 ≤ lower) (order : lower ≤ upper)
    (support : ∀ p ∈ P, p.Prime ∧ lower*(h*log 2) ≤ log (p : ℝ) ∧
      log (p : ℝ) ≤ upper*(h*log 2)) :
    let t₀ := lower*(1000*0.6931471803)
    let x := (upper-lower)/lower
    (∑ p ∈ P, 1/(p : ℝ)) ≤
      x-x^2/2+x^3/3 + 151.3/(4*t₀^4)+181.56/t₀^5+1/(2 : ℝ)^43 := by
  intro t₀ x
  have ell : 0 < lower := (by norm_num : 0 < (0.043 : ℝ)).trans_le lower43
  have log2pos : 0 < log (2 : ℝ) := log_pos (by norm_num)
  have hLog := mul_le_mul_of_nonneg_right height log2pos.le
  have floor : (1000*0.6931471803 : ℝ) ≤ h*log 2 := by linarith only [hLog,log_two_gt_d9]
  have safe : 4 ≤ lower*(1000*0.6931471803) := by
    have b := mul_le_mul_of_nonneg_right lower43 (by norm_num : (0 : ℝ) ≤ 1000*0.6931471803)
    linarith only [b]
  have cut : 43*log 2 ≤ lower*(h*log 2) := by
    have low := mul_le_mul_of_nonneg_left hLog ell.le
    have b := mul_le_mul_of_nonneg_right lower43 (by positivity : 0 ≤ (1000 : ℝ)*log 2)
    linarith only [low,b]
  exact reciprocal_band_from_floor (edge:=43) P (by norm_num) floor ell order safe
    (by simpa only [Nat.cast_ofNat] using cut) support

#print axioms reciprocal_band
#print axioms reciprocal_band_from_floor

end
end OppermannP2.NearLeadingPrimeBand1000
