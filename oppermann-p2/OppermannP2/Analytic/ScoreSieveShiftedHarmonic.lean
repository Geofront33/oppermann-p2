import OppermannP2.Analytic.ScoreSieveShiftedMass

namespace OppermannP2.ScoreSieveShiftedHarmonic

open Finset Real LegendreP2 TentTailCount ScoreSieveShiftedMass
open EulerScoreLaw ScoreSieveLevels ScoreSieveFirstLayer ScoreSieveHarmonic
open ScoreSieveMain (mean markCharge)
open ScoreSieveMarked (ordinaryHeight grossHeight spatialHeight lastHeight richert)
open ScoreSievePhysical (markedPrimes mem_markedPrimes harmonicAt)
open NestedAssembly (c₀)
open NestedLayers NestedBJS
open private upper_price from OppermannP2.Analytic.ScoreSieveMain

noncomputable section

abbrev maxShift : ℝ := 1/1000
abbrev baseParameter : ℝ := ratio * (0.549/ordinaryHeight)

def sensitivity (t : ℝ) : ℝ := ScoreSieveMarked.weight t / (markedExponent t-maxShift)

private theorem ratio_shifted_le {d x : ℝ} (dp : maxShift < d)
    (x0 : 0 ≤ x) (xhi : x ≤ maxShift) : d/(d-x) ≤ 1+x/(d-maxShift) := by
  have diff : 0 < d-x := by linarith only [dp,xhi]
  calc
    d/(d-x) = 1+x/(d-x) := by field_simp; ring
    _ ≤ _ := add_le_add_right
      (div_le_div_of_nonneg_left x0 (sub_pos.mpr dp) (sub_le_sub_left xhi d)) 1

private theorem shifted_base_lower {n s : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) (shift : delta*s ≤ maxShift*logReference n)
    (hz : 3 ≤ cutoff n) :
    c₀ * 1.22714 / baseParameter ≤ mean (cutoff n) (base (logReference n)-s) false := by
  let L := logReference n
  have lp : 0 < L := by linarith only [height]
  have lower : (0.549:ℝ)*L ≤ grossHeight*L-delta*s := by
    norm_num at shift ⊢
    linarith only [shift]
  have h1000 : 1000 ≤ L := height
  have large : 13 ≤ grossHeight*L-delta*s :=
    ((by norm_num : (13:ℝ) ≤ 0.549*1000).trans
      (mul_le_mul_of_nonneg_left h1000 (by norm_num))).trans lower
  rw [base, ← ScoreSieveShiftedCaps.gridLevel_shift]
  have scoreLe : baseParameter ≤ scoreParam (cutoff n) (gridLevel (grossHeight*L-delta*s)) := by
    apply (le_trans _ (parameter_at_1000 theta height large))
    have dpos : 0 < ordinaryHeight*L := mul_pos (by norm_num) lp
    have e : (0.549:ℝ)*L/(ordinaryHeight*L) = 0.549/ordinaryHeight := by field_simp
    rw [baseParameter, ← e]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right lower dpos.le) (by norm_num)
  have two : 2 ≤ baseParameter := by norm_num
  have logBound := (LegendreP2.MainTerm.log_bounds (1057559/310000) 1.22714 1.22715 36
    (by norm_num) (by decide +kernel) (by decide +kernel)).1.le
  push_cast at logBound
  rw [show (1057559/310000:ℝ) = baseParameter-1 by norm_num] at logBound
  have gamma : 0 ≤ c₀ := (by norm_num : (0:ℝ) ≤ 3.562).trans NestedModel.gamma_lower
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left logBound gamma) (by norm_num)).trans
    ((lower_envelope normalized_sieve.1 two).trans
      (lower_mass hz (primesBelow_spec _) (level_positive large) two scoreLe))

private theorem shifted_mark_upper {n p s : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n) (shift : delta*s ≤ maxShift*logReference n)
    (hz : 3 ≤ cutoff n) (hp : p ∈ markedPrimes (logReference n)) :
    let L := logReference n
    let x := delta*s/L
    let t := log p/L
    markCharge L p * mean (cutoff n) (marked L p - s) true ≤
      (c₀/ratio) * (ScoreSieveMarked.weight t/p + x*(sensitivity t/p)) := by
  dsimp only
  let L := logReference n
  let x := delta*s/L
  let t := log p/L
  let d := markedExponent t
  let b := 1 + (max 0 (d/ordinaryHeight-3))^2/4
  let b' := 1 + (max 0 ((d-x)/ordinaryHeight-3))^2/4
  have lp : 0 < L := by linarith only [height]
  obtain ⟨prime,lo,hi⟩ := mem_markedPrimes.mp hp
  have pp : (0:ℝ) < p := by exact_mod_cast prime.pos
  have tlo : ordinaryHeight ≤ t := (le_div_iff₀ lp).mpr
    (by simpa only [log_exp] using log_le_log (exp_pos (ordinaryHeight*L)) lo)
  have thi : t ≤ lastHeight := (div_le_iff₀ lp).mpr
    (by simpa only [log_exp] using log_le_log pp hi.le)
  have x0 : 0 ≤ x := by dsimp [x]; positivity
  have xhi : x ≤ maxShift := (div_le_iff₀ lp).mpr shift
  have dmin : maxShift < d := by
    apply lt_min <;> norm_num at thi ⊢ <;> linarith only [thi]
  have dx : 0 < d-x := by linarith only [dmin,xhi]
  have ex : (d-x)*L = d*L-delta*s := by
    dsimp only [x]
    rw [sub_mul, div_mul_cancel₀ _ lp.ne']
  have e : (d*L-delta*s)/(ordinaryHeight*L) = (d-x)/ordinaryHeight := by
    rw [← ex]
    field_simp
  have scaleEq : maxShift*L = L/1000 := by dsimp [maxShift]; ring
  have capLarge : 13 ≤ d*L-delta*s :=
    (ScoreSieveShiftedCaps.shiftedCaps_large height thi (scaleEq ▸ shift)).2
  have param := parameter_at_1000 theta height capLarge
  rw [e] at param
  have small : (d-x)/ordinaryHeight ≤ 3.5 := by
    have minBound : d ≤ grossHeight-t := min_le_left _ _
    exact (div_le_iff₀ (by norm_num : 0 < ordinaryHeight)).mpr
      (by norm_num at minBound tlo ⊢; linarith only [minBound,tlo,x0])
  have pos : 0 < (d-x)/ordinaryHeight := div_pos dx (by norm_num)
  have mass := (upper_mass hz (primesBelow_spec _) (level_positive capLarge)).trans
    (upper_price pos small param)
  have debit : 0 ≤ markCharge L p :=
    div_nonneg (by norm_num [markCharge]; dsimp [t] at thi; nlinarith only [thi]) pp.le
  have num : b' ≤ b := by
    unfold b' b
    have order : (d-x)/ordinaryHeight-3 ≤ d/ordinaryHeight-3 := by
      norm_num
      linarith only [x0]
    have sq := pow_le_pow_left₀ (le_max_left 0 ((d-x)/ordinaryHeight-3))
      (max_le_max le_rfl order) 2
    linarith only [sq]
  have cm : 0 ≤ c₀ := (by norm_num : (0:ℝ) ≤ 3.562).trans NestedModel.gamma_lower
  rw [marked, ← ScoreSieveShiftedCaps.gridLevel_shift]
  refine (mul_le_mul_of_nonneg_left mass debit).trans ?_
  change markCharge L p * (c₀*b'/(ratio*((d-x)/ordinaryHeight))) ≤ _
  have denom : 0 ≤ ratio*((d-x)/ordinaryHeight) := (mul_pos (by norm_num) pos).le
  apply (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left num cm) denom) debit).trans
  have dpos : 0 < d := (by norm_num : (0:ℝ) < maxShift).trans dmin
  have w0 : 0 ≤ ScoreSieveMarked.weight t := by
    have w : 0 ≤ 1-richert*t := by norm_num at thi ⊢; linarith only [thi]
    unfold ScoreSieveMarked.weight
    rw [show ScoreSieveMarked.level t = d/ordinaryHeight from rfl]
    exact div_nonneg (mul_nonneg w (by positivity)) (div_pos dpos (by norm_num)).le
  change markCharge L p * (c₀*b/(ratio*((d-x)/ordinaryHeight))) ≤
    (c₀/ratio) * (ScoreSieveMarked.weight t/p + x*(sensitivity t/p))
  calc
    _ = (c₀/ratio) * (ScoreSieveMarked.weight t/p) * (d/(d-x)) := by
      have eq : ScoreSieveMarked.level t = d/ordinaryHeight := rfl
      have dn : d ≠ 0 := dpos.ne'
      unfold ScoreSieveMarked.weight
      rw [eq]
      rw [show 1 + (max 0 (d/ordinaryHeight-3))^2/4 = b from rfl]
      have charge : markCharge L p = (1-richert*t)/p := rfl
      rw [charge]
      field_simp [dn, dx.ne', pp.ne']
    _ ≤ (c₀/ratio) * (ScoreSieveMarked.weight t/p) * (1+x/(d-maxShift)) :=
      mul_le_mul_of_nonneg_left (ratio_shifted_le dmin x0 xhi)
        (mul_nonneg (div_nonneg cm (by norm_num)) (div_nonneg w0 pp.le))
    _ = _ := by
      unfold sensitivity
      change _ = (c₀/ratio) * (_ + x*((ScoreSieveMarked.weight t/(d-maxShift))/p))
      ring

/-- The same positive normalized main term applies to all heights
in the shifted upper-ray argument once the marked sensitivity is bounded. -/
theorem averaged_harmonic_lower {n : ℕ} (theta : DyadicPrimeMass.Theta4)
    (height : 1000 ≤ logReference n)
    (marks : (∑ p ∈ markedPrimes (logReference n), sensitivity (log p/logReference n) / p) ≤ 1.028) :
    0.00681 < triangularMean (shiftWidth (logReference n)) (harmonic n) := by
  let L := logReference n
  let W := shiftWidth L
  let P := markedPrimes L
  let u : ℝ := 0.896 * 1.22714 / baseParameter - 0.24592282/ratio
  let v : ℝ := 1.028/ratio
  have lp : 0 < L := by linarith only [height]
  have hz : 3 ≤ cutoff n := by
    have e : (3:ℝ) ≤ ordinaryHeight*L+1 := by norm_num at height ⊢; linarith only [height]
    exact e.trans (add_one_le_exp _)
  have wpos : 0 < W := by simp [W,shiftWidth]
  have cm : 0 ≤ c₀ := (by norm_num : (0:ℝ) ≤ 3.562).trans NestedModel.gamma_lower
  have integral := ScoreSieveMarked.marked_prime_mass_lt_at_1000 theta height P
    (fun p hp => let ⟨pprime,low,high⟩ := mem_markedPrimes.mp hp; ⟨pprime,low,high.le⟩)
  have one (s : ℕ) (ss : delta*s ≤ maxShift*L) : c₀ * (u-v*(delta*(s:ℝ)/L)) ≤ harmonic n s := by
    let x := delta*s/L
    have x0 : 0 ≤ x := by dsimp [x]; positivity
    have weighted := sum_le_sum (fun p hp => shifted_mark_upper theta height ss hz hp)
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at weighted
    have cap := mul_le_mul_of_nonneg_left
      (add_le_add integral.le (mul_le_mul_of_nonneg_left marks x0))
      (div_nonneg cm (by norm_num : 0 ≤ ratio))
    have baseBound := mul_le_mul_of_nonneg_left (shifted_base_lower theta height ss hz)
      (by norm_num : (0:ℝ) ≤ 0.896)
    change c₀ * (u-v*x) ≤ 0.896 * mean (cutoff n) (base L-s) false -
      ∑ p ∈ P, markCharge L p * mean (cutoff n) (marked L p-s) true
    refine (le_of_eq ?_).trans (sub_le_sub baseBound (weighted.trans cap))
    dsimp only [u,v]
    ring
  have shiftAvg : triangularMean W (fun s => delta * (s:ℝ)/L) ≤ 1/2000 :=
    mean_level_loss lp
  have lower := mean_mono (W:=W) (f:=fun s => c₀ * (u-v*(delta*(s:ℝ)/L))) (g:=harmonic n) (fun a ha b hb =>
    one (a+b) (by
      have size := ScoreSieveShiftedCaps.shift_size ha hb lp.le
      have scaleEq : maxShift*L = L/1000 := by dsimp [maxShift]; ring
      rw [scaleEq]
      exact size))
  rw [mean_mul, mean_sub, mean_const wpos, mean_mul] at lower
  have vpos : 0 ≤ v := by norm_num [v]
  have positive : 0 ≤ u-v*(1/2000) := by norm_num [u,v]
  have cmp : c₀*(u-v*(1/2000)) ≤ triangularMean W (harmonic n) :=
    (mul_le_mul_of_nonneg_left (sub_le_sub_left (mul_le_mul_of_nonneg_left shiftAvg vpos) _) cm).trans lower
  have cc := mul_le_mul_of_nonneg_right NestedModel.gamma_lower positive
  exact (by norm_num [u,v] : (0.00681:ℝ) < 3.562*(u-v*(1/2000))).trans_le (cc.trans cmp)

#print axioms averaged_harmonic_lower

end
end OppermannP2.ScoreSieveShiftedHarmonic
