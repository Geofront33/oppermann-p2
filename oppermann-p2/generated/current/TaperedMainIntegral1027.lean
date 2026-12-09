import AdaptiveMarkedDepth
import ShiftedMainMarkMass

/-! The tapered marked weight has one curved branch followed by three
linear-fractional branches. Each of the latter is the same Abel weight
after rescaling its intercept. -/
namespace OppermannP2.TaperedMainIntegral1027

open Real Set Finset ScoreSieveMarked
open LegendreP2.DyadicPrimeMass (Theta4)
open ExplicitPrimeEstimates (reciprocalRadius reciprocalRadius_antitone)
open private first_weight_integral correction from OppermannP2.Analytic.ScoreSieveMarkedIntegral
open private taperRate taper_derivative taperRate_continuous first_derivative firstRate_continuous
  firstRate_nonpos sum_primeBand_split score_mem from OppermannP2.Analytic.ScoreSieveMarkedIntegralMass
open scoped Interval

noncomputable section

def spatialSeamAt (spatial : ℝ) : ℝ := 2*spatial-grossHeight
def taperedSeamAt (spatial : ℝ) : ℝ := spatialHeight+lastHeight-spatial

abbrev spatialSeam : ℝ := spatialSeamAt 0.498
abbrev taperedSeam : ℝ := taperedSeamAt 0.498
abbrev spatialIntercept : ℝ := 0.498
abbrev taperedIntercept : ℝ := (spatialHeight+lastHeight)/2

def weightAt (spatial t : ℝ) : ℝ :=
  let s := AdaptiveMarkedDepth.depthAt spatial t / ordinaryHeight
  (1-richert*t)*(1+(max 0 (s-3))^2/4)/s

def weight (t : ℝ) : ℝ := weightAt 0.498 t

def affineWeight (c a t : ℝ) : ℝ := (ordinaryHeight/a)*taper c t

private theorem depth_eq_first_at {spatial t : ℝ} (top : spatial ≤ 0.499)
    (ht : t ≤ spatialSeamAt spatial) :
    AdaptiveMarkedDepth.depthAt spatial t = grossHeight-t := by
  unfold AdaptiveMarkedDepth.depthAt
  rw [min_eq_left]
  apply le_min <;> norm_num [spatialSeamAt] at ht ⊢ <;> linarith only [ht,top]

private theorem depth_eq_spatial_at {spatial t : ℝ}
    (hlo : spatialSeamAt spatial ≤ t) (hhi : t ≤ taperedSeamAt spatial) :
    AdaptiveMarkedDepth.depthAt spatial t = 2*(spatial-t) := by
  unfold AdaptiveMarkedDepth.depthAt
  rw [show 2*spatial-2*t = 2*(spatial-t) by ring,
    min_eq_left (show 2*(spatial-t) ≤ _ by norm_num [taperedSeamAt] at hhi ⊢; linarith),
    min_eq_right (show 2*(spatial-t) ≤ _ by norm_num [spatialSeamAt] at hlo ⊢; linarith)]

private theorem depth_eq_tapered_at {spatial t : ℝ} (top : spatial ≤ 0.499)
    (ht : taperedSeamAt spatial ≤ t) :
    AdaptiveMarkedDepth.depthAt spatial t = 4*(taperedIntercept-t) := by
  unfold AdaptiveMarkedDepth.depthAt
  have e : 2*spatialHeight-2*t+2*(lastHeight-t) = 4*(taperedIntercept-t) := by ring
  rw [e, min_eq_right (show 4*(taperedIntercept-t) ≤ _ by
      norm_num [taperedSeamAt] at ht ⊢; linarith only [ht]),
    min_eq_right (show 4*(taperedIntercept-t) ≤ _ by
      norm_num [taperedSeamAt] at ht ⊢; linarith only [ht,top])]

private theorem weight_first_at {spatial t : ℝ} (low : 0.498 ≤ spatial) (top : spatial ≤ 0.499)
    (ht : t ≤ firstSeam) : weightAt spatial t = firstWeight t := by
  rw [← ScoreSieveMarked.weight_first ht]
  unfold weightAt ScoreSieveMarked.weight ScoreSieveMarked.level
  rw [depth_eq_first_at top (ht.trans (by norm_num [spatialSeamAt]; linarith only [low])), min_eq_left]
  norm_num at ht ⊢
  linarith only [ht]

private theorem weight_middle_at {spatial t : ℝ} (top : spatial ≤ 0.499)
    (hlo : firstSeam ≤ t) (hhi : t ≤ spatialSeamAt spatial) :
    weightAt spatial t = affineWeight grossHeight 1 t := by
  dsimp only [weightAt,affineWeight,taper]
  rw [depth_eq_first_at top hhi, max_eq_left (show (grossHeight-t)/ordinaryHeight-3 ≤ 0 by
    norm_num at hlo ⊢; linarith)]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),div_eq_mul_inv,mul_inv_rev]
  ring

private theorem weight_spatial_at {spatial t : ℝ} (low : 0.498 ≤ spatial)
    (hlo : spatialSeamAt spatial ≤ t) (hhi : t ≤ taperedSeamAt spatial) :
    weightAt spatial t = affineWeight spatial 2 t := by
  dsimp only [weightAt,affineWeight,taper]
  rw [depth_eq_spatial_at hlo hhi, max_eq_left (show 2*(spatial-t)/ordinaryHeight-3 ≤ 0 by
    norm_num [spatialSeamAt] at hlo ⊢; linarith only [low,hlo])]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),div_eq_mul_inv,mul_inv_rev]
  ring

private theorem weight_tapered_at {spatial t : ℝ} (top : spatial ≤ 0.499)
    (hlo : taperedSeamAt spatial ≤ t) :
    weightAt spatial t = affineWeight taperedIntercept 4 t := by
  dsimp only [weightAt,affineWeight,taper]
  rw [depth_eq_tapered_at top hlo, max_eq_left (show 4*(taperedIntercept-t)/ordinaryHeight-3 ≤ 0 by
    norm_num [taperedSeamAt] at hlo ⊢; linarith only [top,hlo])]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),div_eq_mul_inv,mul_inv_rev]
  ring

def integralAt (spatial : ℝ) : ℝ :=
  (∫ t in ordinaryHeight..firstSeam, firstWeight t / t) +
  (∫ t in firstSeam..spatialSeamAt spatial, affineWeight grossHeight 1 t / t) +
  (∫ t in spatialSeamAt spatial..taperedSeamAt spatial, affineWeight spatial 2 t / t) +
  (∫ t in taperedSeamAt spatial..lastHeight, affineWeight taperedIntercept 4 t / t)

def integral : ℝ := integralAt 0.498

private theorem affine_integral (c a i j : ℝ) :
    (∫ t in i..j, affineWeight c a t / t) =
      (ordinaryHeight/a)*LegendreP2.MainTerm.J c richert i j := by
  rw [LegendreP2.MainTerm.J, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  unfold affineWeight taper
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem integral_eval_at {spatial : ℝ} (low : 0.498 ≤ spatial) (top : spatial ≤ 0.499) :
    integralAt spatial =
      (13 * ordinaryHeight / 4) *
        ((log (firstSeam / ordinaryHeight) +
          (grossHeight * richert - 1)*log ((grossHeight-firstSeam)/(grossHeight-ordinaryHeight))) /
            grossHeight) +
      (((grossHeight - 6*ordinaryHeight) *
          (log (firstSeam/ordinaryHeight) - richert*(firstSeam-ordinaryHeight))) -
        (firstSeam-ordinaryHeight-richert*(firstSeam^2-ordinaryHeight^2)/2))/(4*ordinaryHeight) +
      ordinaryHeight *
        ((log ((spatialSeamAt spatial)/firstSeam) +
          (grossHeight*richert-1)*log ((grossHeight-(spatialSeamAt spatial))/(grossHeight-firstSeam))) /
            grossHeight) +
      (ordinaryHeight/2) *
        ((log ((taperedSeamAt spatial)/(spatialSeamAt spatial)) +
          (spatial*richert-1)*log ((spatial-(taperedSeamAt spatial))/(spatial-(spatialSeamAt spatial)))) /
            spatial) +
      (ordinaryHeight/4) *
        ((log (lastHeight/(taperedSeamAt spatial)) +
          (taperedIntercept*richert-1)*log ((taperedIntercept-lastHeight)/(taperedIntercept-(taperedSeamAt spatial)))) /
            taperedIntercept) := by
  have ss : firstSeam ≤ spatialSeamAt spatial := by norm_num [spatialSeamAt]; linarith only [low]
  have st : spatialSeamAt spatial ≤ taperedSeamAt spatial := by
    norm_num [spatialSeamAt,taperedSeamAt]; linarith only [top]
  have ts : taperedSeamAt spatial ≤ lastHeight := by norm_num [taperedSeamAt]; linarith only [low]
  have sp : spatialSeamAt spatial < grossHeight := by norm_num [spatialSeamAt]; linarith only [top]
  have tp : taperedSeamAt spatial < spatial := by norm_num [taperedSeamAt]; linarith only [low]
  have pos : 0 < taperedSeamAt spatial :=
    lt_of_lt_of_le (by norm_num : 0 < firstSeam) (ss.trans st)
  rw [integralAt, first_weight_integral, affine_integral, affine_integral, affine_integral,
    LegendreP2.MainTerm.J_eq (by norm_num) (by norm_num) (by norm_num),
    LegendreP2.MainTerm.J_eq (by norm_num) ss sp,
    LegendreP2.MainTerm.J_eq ((by norm_num : 0 < firstSeam).trans_le ss) st tp,
    LegendreP2.MainTerm.J_eq pos ts (by norm_num)]
  have hc : correction firstSeam-correction ordinaryHeight =
      ((grossHeight-6*ordinaryHeight)*
        (log (firstSeam/ordinaryHeight)-richert*(firstSeam-ordinaryHeight)) -
        (firstSeam-ordinaryHeight-richert*(firstSeam^2-ordinaryHeight^2)/2))/(4*ordinaryHeight) := by
    rw [log_div (by norm_num : firstSeam ≠ 0) (by norm_num : ordinaryHeight ≠ 0)]
    unfold correction
    ring
  rw [hc, div_one]

theorem integral_lt : integral < 0.243218808 := by
  have log₁ := LegendreP2.MainTerm.log_bounds (89/62) 0.361501984686 0.361501984688 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₂ := LegendreP2.MainTerm.log_bounds (62/71) (-0.135545491998) (-0.135545491995) 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₃ := LegendreP2.MainTerm.log_bounds (223/178) 0.225388221167 0.225388221169 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₄ := LegendreP2.MainTerm.log_bounds (104/93) 0.111791405987 0.111791405989 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₅ := LegendreP2.MainTerm.log_bounds (1754377/1700821) 0.031002732479 0.031002732482 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₆ := LegendreP2.MainTerm.log_bounds (72373/99151) (-0.314810638985) (-0.314810638982) 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₇ := LegendreP2.MainTerm.log_bounds (1812500/1754377) 0.032593299605 0.032593299608 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₈ := LegendreP2.MainTerm.log_bounds (114000/72373) 0.454365146733 0.454365146736 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have mul₃ : log (223/89) = log (223/178)+log 2 := by
    rw [show (223/89:ℝ) = (223/178)*2 by norm_num, log_mul (by norm_num) (by norm_num)]
  have mul₄ : log (26/93) = log (104/93)-2*log 2 := by
    rw [show (26/93:ℝ) = (104/93)/2^(2:ℕ) by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  have mul₈ : log (14250/72373) = log (114000/72373)-3*log 2 := by
    rw [show (14250/72373:ℝ) = (114000/72373)/2^(3:ℕ) by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  push_cast at log₁ log₂ log₃ log₄ log₅ log₆ log₇ log₈
  have lo := Real.log_two_gt_d9
  have hi := Real.log_two_lt_d9
  rw [integral, integral_eval_at le_rfl (by norm_num), show firstSeam / ordinaryHeight = 89/62 by norm_num,
    show (grossHeight-firstSeam)/(grossHeight-ordinaryHeight) = 62/71 by norm_num,
    show spatialSeamAt (0.498:ℝ) = (223/500:ℝ) by norm_num [spatialSeamAt],
    show taperedSeamAt (0.498:ℝ) = (1754377/3813500:ℝ) by norm_num [taperedSeamAt],
    show (223/500:ℝ)/firstSeam = 223/89 by norm_num,
    show (grossHeight-(223/500:ℝ))/(grossHeight-firstSeam) = 26/93 by norm_num,
    show (1754377/3813500:ℝ)/(223/500:ℝ) = 1754377/1700821 by norm_num,
    show ((0.498:ℝ)-(1754377/3813500:ℝ))/((0.498:ℝ)-(223/500:ℝ)) = 72373/99151 by norm_num,
    show lastHeight/(1754377/3813500:ℝ) = 1812500/1754377 by norm_num,
    show (taperedIntercept-lastHeight)/(taperedIntercept-(1754377/3813500:ℝ)) = 14250/72373 by norm_num,
    mul₃,mul₄,mul₈]
  norm_num at *
  linarith only [log₁.1,log₁.2,log₂.2,log₃.2,log₄.2,log₅.2,log₆.2,log₇.2,log₈.2,lo,hi]

theorem integral_lt_1000 : integralAt 0.49895 < 0.243181880 := by
  have log₁ := LegendreP2.MainTerm.log_bounds (89/62) 0.361501984686 0.361501984688 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₂ := LegendreP2.MainTerm.log_bounds (62/71) (-0.135545491998) (-0.135545491995) 20
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₃ := LegendreP2.MainTerm.log_bounds (4479/3560) (0.229639262359) (0.229639262364) 24
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have mul₃ : log (4479/1780) = log (4479/3560) + 1*log 2 := by
    rw [show (4479/1780:ℝ) = (4479/3560)*2^(1:ℕ) by norm_num,
      log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have log₄ := LegendreP2.MainTerm.log_bounds (1021/930) (0.093353232015) (0.093353232020) 24
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have mul₄ : log (1021/3720) = log (1021/930) - 2*log 2 := by
    rw [show (1021/3720:ℝ) = (1021/930)/2^(2:ℕ) by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  have log₅ := LegendreP2.MainTerm.log_bounds (23343389/22774222) (0.024684535387) (0.024684535392) 24
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₆ := LegendreP2.MainTerm.log_bounds (6079666/7787167) (-0.247527362109) (-0.247527362104) 24
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₇ := LegendreP2.MainTerm.log_bounds (72500000/70030167) (0.034660455501) (0.034660455506) 24
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have log₈ := LegendreP2.MainTerm.log_bounds (2280000/3039833) (-0.287627136735) (-0.287627136730) 24
    (by norm_num) (by decide +kernel) (by decide +kernel)
  have mul₈ : log (570000/3039833) = log (2280000/3039833) - 2*log 2 := by
    rw [show (570000/3039833:ℝ) = (2280000/3039833)/2^(2:ℕ) by norm_num,
      log_div (by norm_num) (by norm_num), log_pow]
    norm_num
  push_cast at log₁ log₂ log₃ log₄ log₅ log₆ log₇ log₈
  have lo := Real.log_two_gt_d9
  have hi := Real.log_two_lt_d9
  rw [integral_eval_at (by norm_num) (by norm_num),
    show firstSeam / ordinaryHeight = 89/62 by norm_num,
    show (grossHeight-firstSeam)/(grossHeight-ordinaryHeight) = 62/71 by norm_num,
    show spatialSeamAt (0.49895:ℝ) = (4479/10000:ℝ) by norm_num [spatialSeamAt],
    show taperedSeamAt (0.49895:ℝ) = (70030167/152540000:ℝ) by norm_num [taperedSeamAt],
    show (4479/10000:ℝ)/firstSeam = 4479/1780 by norm_num,
    show (grossHeight-(4479/10000:ℝ))/(grossHeight-firstSeam) = 1021/3720 by norm_num,
    show (70030167/152540000:ℝ)/(4479/10000:ℝ) = 23343389/22774222 by norm_num,
    show ((0.49895:ℝ)-(70030167/152540000:ℝ))/((0.49895:ℝ)-(4479/10000:ℝ)) = 6079666/7787167 by norm_num,
    show lastHeight/(70030167/152540000:ℝ) = 72500000/70030167 by norm_num,
    show (taperedIntercept-lastHeight)/(taperedIntercept-(70030167/152540000:ℝ)) = 570000/3039833 by norm_num,
    mul₃,mul₄,mul₈]
  norm_num at *
  linarith only [log₁.1,log₁.2,log₂.2,log₃.2,log₄.2,log₅.2,log₆.2,log₇.2,log₈.2,lo,hi]

private theorem radius_nonneg {t : ℝ} (ht : 80 ≤ t) : 0 ≤ reciprocalRadius t := by
  change 0 ≤ 151.3/(4*t^4)+151.3/(5*t^5)+151.3/t^5
  have : 0 < t := by linarith only [ht]
  positivity

private theorem radius_le_at_80 {t : ℝ} (ht : 80 ≤ t) :
    reciprocalRadius t ≤ 0.000001 := by
  apply (reciprocalRadius_antitone (by norm_num : (0:ℝ) < 80) ht).trans
  change 151.3/(4*(80:ℝ)^4)+151.3/(5*(80:ℝ)^5)+151.3/(80:ℝ)^5 ≤ 0.000001
  norm_num

private theorem affine_band_le (theta : Theta4) {L i j c a : ℝ}
    (lp : 0 < L) (hi : 0 < i) (hij : i ≤ j) (h80 : 80 ≤ i*L)
    (hcap : j < c) (hslope : 0 < a) (hc : 1 ≤ richert*c) (hlast : j ≤ lastHeight)
    (hstart : affineWeight c a i ≤ 1/4) :
    (∑ p ∈ primeBand (exp (i*L)) (exp (j*L)), affineWeight c a (log p/L)/p) ≤
      (∫ t in i..j, affineWeight c a t / t) + 0.00000025 := by
  have scale : 0 ≤ ordinaryHeight/a := div_nonneg (by norm_num) hslope.le
  have wEnd : 0 ≤ affineWeight c a j := by
    unfold affineWeight taper
    have h : 0 ≤ 1-richert*j := by norm_num at hlast ⊢; linarith only [hlast]
    exact mul_nonneg scale (div_nonneg h (sub_pos.mpr hcap).le)
  refine (weighted_log_band_le theta lp hi hij (by linarith only [h80])
    (fun _ ht => (taper_derivative (ht.2.trans_lt hcap)).const_mul (ordinaryHeight/a))
    ((taperRate_continuous hcap).const_mul _)
    (fun _ _ => mul_nonpos_of_nonneg_of_nonpos scale
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hc) (sq_nonneg _))) wEnd).trans ?_
  have err := (mul_le_mul_of_nonneg_right hstart (radius_nonneg h80)).trans
    (mul_le_mul_of_nonneg_left (radius_le_at_80 h80) (by norm_num : (0:ℝ) ≤ 1/4))
  rw [show (1/4:ℝ)*0.000001 = 0.00000025 by norm_num] at err
  exact add_le_add le_rfl err

private theorem first_band_le (theta : Theta4) {L : ℝ} (lp : 0 < L)
    (h80 : 80 ≤ ordinaryHeight*L) :
    (∑ p ∈ primeBand (exp (ordinaryHeight*L)) (exp (firstSeam*L)), firstWeight (log p/L)/p) ≤
      (∫ t in ordinaryHeight..firstSeam, firstWeight t / t) + 0.00000025 := by
  refine (weighted_log_band_le theta lp (by norm_num : 0 < ordinaryHeight)
    (by norm_num : ordinaryHeight ≤ firstSeam) (by linarith only [h80])
    (fun t ht => first_derivative (ht.2.trans_lt (by norm_num))) firstRate_continuous
    (fun _ ht => firstRate_nonpos ht.2) (by norm_num [firstWeight,taper])).trans ?_
  have err := (mul_le_mul_of_nonneg_right
    (by norm_num [firstWeight,taper] : firstWeight ordinaryHeight ≤ 1/4)
    (radius_nonneg h80)).trans
    (mul_le_mul_of_nonneg_left (radius_le_at_80 h80) (by norm_num : (0:ℝ) ≤ 1/4))
  rw [show (1/4:ℝ)*0.000001 = 0.00000025 by norm_num] at err
  exact add_le_add le_rfl err

theorem open_mass_le_at (theta : Theta4) {spatial : ℝ}
    (lower : 0.498 ≤ spatial) (upper : spatial ≤ 0.499) {L : ℝ} (h80 : 80 ≤ ordinaryHeight*L) :
    (∑ p ∈ primeBand (exp (ordinaryHeight*L)) (exp (lastHeight*L)), weightAt spatial (log p/L)/p) ≤
      integralAt spatial+0.000001 := by
  have lp : 0 < L := by norm_num at h80; linarith only [h80]
  have anchor {t : ℝ} (ht : ordinaryHeight ≤ t) : 80 ≤ t*L :=
    h80.trans (mul_le_mul_of_nonneg_right ht lp.le)
  have rise {a b : ℝ} (hab : a ≤ b) : exp (a*L) ≤ exp (b*L) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right hab lp.le)
  have s₁ : firstSeam ≤ spatialSeamAt spatial := by norm_num [spatialSeamAt]; linarith only [lower]
  have s₂ : spatialSeamAt spatial ≤ taperedSeamAt spatial := by
    norm_num [spatialSeamAt,taperedSeamAt]; linarith only [upper]
  have s₃ : taperedSeamAt spatial ≤ lastHeight := by norm_num [taperedSeamAt]; linarith only [lower]
  have s₀ : ordinaryHeight ≤ firstSeam := by norm_num
  have e₁ : (∑ p ∈ primeBand (exp (ordinaryHeight*L)) (exp (firstSeam*L)), weightAt spatial (log p/L)/p) =
      ∑ p ∈ primeBand (exp (ordinaryHeight*L)) (exp (firstSeam*L)), firstWeight (log p/L)/p :=
    sum_congr rfl fun p hp => by rw [weight_first_at lower upper (score_mem lp hp).2]
  have e₂ : (∑ p ∈ primeBand (exp (firstSeam*L)) (exp ((spatialSeamAt spatial)*L)), weightAt spatial (log p/L)/p) =
      ∑ p ∈ primeBand (exp (firstSeam*L)) (exp ((spatialSeamAt spatial)*L)), affineWeight grossHeight 1 (log p/L)/p :=
    sum_congr rfl fun p hp => by
      obtain ⟨lo,hi⟩ := score_mem lp hp
      rw [weight_middle_at upper lo hi]
  have e₃ : (∑ p ∈ primeBand (exp ((spatialSeamAt spatial)*L)) (exp ((taperedSeamAt spatial)*L)), weightAt spatial (log p/L)/p) =
      ∑ p ∈ primeBand (exp ((spatialSeamAt spatial)*L)) (exp ((taperedSeamAt spatial)*L)), affineWeight spatial 2 (log p/L)/p :=
    sum_congr rfl fun p hp => by
      obtain ⟨lo,hi⟩ := score_mem lp hp
      rw [weight_spatial_at lower lo hi]
  have e₄ : (∑ p ∈ primeBand (exp ((taperedSeamAt spatial)*L)) (exp (lastHeight*L)), weightAt spatial (log p/L)/p) =
      ∑ p ∈ primeBand (exp ((taperedSeamAt spatial)*L)) (exp (lastHeight*L)), affineWeight taperedIntercept 4 (log p/L)/p :=
    sum_congr rfl fun p hp => by rw [weight_tapered_at upper (score_mem lp hp).1]
  rw [sum_primeBand_split (exp_nonneg _) (rise (by norm_num : ordinaryHeight ≤ firstSeam))
        (rise (by norm_num : firstSeam ≤ lastHeight)),
    sum_primeBand_split (exp_nonneg _) (rise (s₁))
        (rise (s₂.trans s₃)),
    sum_primeBand_split (exp_nonneg _) (rise (s₂))
        (rise (s₃)), e₁,e₂,e₃,e₄]
  have h₁ := first_band_le theta lp h80
  have h₂ := affine_band_le (c:=grossHeight) theta lp (by norm_num : 0 < firstSeam)
    (s₁) (anchor (by norm_num : ordinaryHeight ≤ firstSeam))
    (by norm_num [spatialSeamAt]; linarith only [upper]) (by norm_num : (0:ℝ) < 1)
    (by norm_num) (s₂.trans s₃) (by norm_num [affineWeight,taper])
  have h₃ := affine_band_le (c:=spatial) theta lp ((by norm_num : 0 < firstSeam).trans_le s₁)
    (s₂) (anchor (s₀.trans s₁))
    (by norm_num [taperedSeamAt]; linarith only [lower]) (by norm_num : (0:ℝ) < 2)
    (by norm_num [richert] <;> linarith only [lower]) s₃ (by
      have d : 0 < spatial-spatialSeamAt spatial := by
        norm_num [spatialSeamAt]; linarith only [upper]
      unfold affineWeight taper
      rw [← mul_div_assoc]
      apply (div_le_iff₀ d).mpr
      norm_num [spatialSeamAt]
      linarith only [lower,upper])
  have h₄ := affine_band_le (c:=taperedIntercept) theta lp ((by norm_num : 0 < firstSeam).trans_le (s₁.trans s₂))
    (s₃) (anchor ((s₀.trans s₁).trans s₂))
    (by norm_num : lastHeight < taperedIntercept) (by norm_num : (0:ℝ) < 4)
    (by norm_num) le_rfl (by
      have d : 0 < taperedIntercept-taperedSeamAt spatial := by
        norm_num [taperedSeamAt]; linarith only [lower]
      unfold affineWeight taper
      rw [← mul_div_assoc]
      apply (div_le_iff₀ d).mpr
      norm_num [taperedSeamAt]
      linarith only [lower,upper])
  unfold integralAt
  linarith only [h₁,h₂,h₃,h₄]

private theorem weight_nonneg_at {spatial t : ℝ} (low : 0.498 ≤ spatial) (hi : t ≤ lastHeight) :
    0 ≤ weightAt spatial t := by
  have dpos : 0 < AdaptiveMarkedDepth.depthAt spatial t := by
    unfold AdaptiveMarkedDepth.depthAt
    apply lt_min
    · norm_num at hi ⊢
      linarith only [hi]
    · apply lt_min <;> norm_num at hi ⊢ <;> linarith only [hi,low]
  have taper0 : 0 ≤ 1-richert*t := by norm_num at hi ⊢; linarith only [hi]
  unfold weightAt
  positivity

theorem prime_mass_le_at (theta : Theta4) {spatial L : ℝ}
    (lower : 0.498 ≤ spatial) (upper : spatial ≤ 0.499) (h80 : 80 ≤ ordinaryHeight*L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ exp (ordinaryHeight*L) ≤ p ∧
      (p:ℝ) ≤ exp (lastHeight*L)) :
    (∑ p ∈ P, weightAt spatial (log p/L)/p) ≤ integralAt spatial+0.00000125 := by
  classical
  let a := exp (ordinaryHeight*L)
  let b := exp (lastHeight*L)
  let e : Finset ℕ := P.filter (fun p : ℕ => (p:ℝ) = a)
  have lp : 0 < L := by norm_num at h80; linarith only [h80]
  have ha : 0 < a := exp_pos _
  have he : e ⊆ P := filter_subset _ _
  have hsub : P \ e ⊆ primeBand a b := by
    intro p hp
    obtain ⟨hpP,hpe⟩ := mem_sdiff.mp hp
    obtain ⟨prime,lo,hi⟩ := hP p hpP
    have strict : a < p := lt_of_le_of_ne lo (fun eq => hpe (mem_filter.mpr ⟨hpP,eq.symm⟩))
    exact (mem_primeBand ha.le (exp_nonneg _)).mpr ⟨prime,strict,hi⟩
  have bulk := (sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => weightAt spatial (log p/L)/p) hsub
      (fun p hp _ => div_nonneg (weight_nonneg_at lower (score_mem (p:=p) lp hp).2) (Nat.cast_nonneg _))).trans
    (open_mass_le_at theta lower upper h80)
  have one : e ⊆ {⌊a⌋₊} := by
    intro p hp
    rw [Finset.mem_singleton, ← (mem_filter.mp hp).2, Nat.floor_natCast]
  have aLarge : (1000000:ℝ) ≤ a := by
    have exp30 : (30:ℝ)*log 2 ≤ ordinaryHeight*L := by
      linarith only [h80,Real.log_two_lt_d9]
    have p := exp_le_exp.mpr exp30
    rw [show (30:ℝ)*log 2 = (30:ℕ)*log 2 by norm_num, Real.exp_nat_mul,
      exp_log (by norm_num : (0:ℝ) < 2)] at p
    exact (by norm_num : (1000000:ℝ) ≤ 2^(30:ℕ)).trans p
  have edge : (∑ p ∈ e, weightAt spatial (log p/L)/p) ≤ 0.00000025 := by
    have same : (∑ p ∈ e, weightAt spatial (log p/L)/p) = ∑ _p ∈ e, weightAt spatial ordinaryHeight/a := by
      apply sum_congr rfl
      intro p hp
      rw [(mem_filter.mp hp).2]
      have x : log a/L = ordinaryHeight := by
        dsimp only [a]
        rw [log_exp,mul_div_cancel_right₀ _ lp.ne']
      rw [x]
    rw [same]
    refine (sum_le_sum_of_subset_of_nonneg (f := fun _ : ℕ => weightAt spatial ordinaryHeight/a) one
      (fun _ _ _ => div_nonneg (weight_nonneg_at lower (by norm_num)) ha.le)).trans ?_
    rw [sum_singleton]
    have start : weightAt spatial ordinaryHeight ≤ 1/4 := by
      rw [weight_first_at lower upper (by norm_num)]
      norm_num [firstWeight,taper]
    exact (div_le_div_of_nonneg_right start ha.le).trans
      ((div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1/4)
        (by norm_num : (0:ℝ) < 1000000) aLarge).trans_eq (by norm_num))
  have eq := sum_sdiff (f := fun p : ℕ => weightAt spatial (log p/L)/p) he
  linarith only [eq,bulk,edge]

theorem open_mass_le (theta : Theta4) {L : ℝ} (h80 : 80 ≤ ordinaryHeight*L) :
    (∑ p ∈ primeBand (exp (ordinaryHeight*L)) (exp (lastHeight*L)), weight (log p/L)/p) ≤
      integral+0.000001 :=
  open_mass_le_at theta le_rfl (by norm_num) h80

theorem prime_mass_lt (theta : Theta4) {L : ℝ} (h80 : 80 ≤ ordinaryHeight*L)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ exp (ordinaryHeight*L) ≤ p ∧
      (p:ℝ) ≤ exp (lastHeight*L)) :
    (∑ p ∈ P, weight (log p/L)/p) < 0.2432201 := by
  have pay := prime_mass_le_at theta (spatial:=0.498) le_rfl (by norm_num) h80 P hP
  change (∑ p ∈ P, weight (log p/L)/p) ≤ integral+0.00000125 at pay
  linarith only [pay,integral_lt]

#print axioms integral_lt
#print axioms open_mass_le
#print axioms prime_mass_lt

end
end OppermannP2.TaperedMainIntegral1027
