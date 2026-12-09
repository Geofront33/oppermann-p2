import PureMarkRay1398
import FeeWeightedInverse

namespace OppermannP2.PureMarkRay1230

open Real Finset PrefixPureRay PrefixPurePrice
open private M dyad dpos mprod dneg dadd diameter_cap small_inv
  from OppermannP2.Analytic.HeadTail.PrefixPureGeometryAudit
open private small_pos from OppermannP2.Analytic.HeadTail.MonotoneHighMarkScalar1500Audit
open private dyad_bound from OppermannP2.Analytic.HeadTail.HeadTailLowScalarAudit

noncomputable section

abbrev shortCut : ℝ := 0.076718

def eta (b L : ℝ) : ℝ := sqrt (0.501/(b*L))

private theorem nonzero_sum (T : Finset (ℕ×ℕ)) {h r w : ℝ} (h0 : 0 ≤ h)
    (rad : 0.4851*dyad (h/2) ≤ r) (wCap : w ≤ 0.0875)
    (degree : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ w*h) :
    (∑ k∈T,V h r k) ≤ 2*(1400*(h+1)^2*dyad (-0.040625*h)) := by
  calc
    _ ≤ ∑ _ ∈ T, (1248+1360)*dyad (-0.040625*h) := by
      apply sum_le_sum
      intro k hk
      have coarse := (short k hk).trans (mul_le_mul_of_nonneg_right wCap h0)
      exact (add_le_add (small_inv rad _ _ (degree k hk) coarse)
        (small_pos h0 rad _ _ (degree k hk) coarse)).trans_eq (by ring)
    _ = (T.card:ℝ)*((1248+1360)*dyad (-0.040625*h)) := by simp
    _ ≤ (h+1)^2*((1248+1360)*dyad (-0.040625*h)) :=
      mul_le_mul_of_nonneg_right (diameter_cap T h0 degree)
        (mul_nonneg (by norm_num) (dpos _).le)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (sq_nonneg (h+1)) (dpos (-0.040625*h)).le]

private theorem diagonal_sum (T : Finset (ℕ×ℕ)) {h r C w : ℝ}
    (h0 : 0 ≤ h) (c0 : 0 ≤ C) (w0 : 0 ≤ w)
    (rad : 0.4851*dyad (h/2) ≤ r)
    (gcdLog : ∀ v ≤ w*(h*log 2), sqrt (2*(4+v/2)) ≤ C)
    (short : ∀ k∈T, (k.2:ℝ) ≤ w*h)
    (marked : ∀ k∈T, 2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h) :
    (∑ k∈T,D r k) ≤ 2*((10.05*C/0.4851)*(w*h+1)*dyad (-(1/58:ℝ)*h)) := by
  have rp : 0 < r := (mul_pos (by norm_num) (dpos _)).trans_le rad
  have box (k : ℕ×ℕ) (hk : k∈T) :
      D r k ≤ (10.05*C/r)*dyad ((k.1:ℝ)+(k.2:ℝ)/2) := by
    have logM : log (M k.2) ≤ w*(h*log 2) := by
      rw [show log (M k.2)=(k.2:ℝ)*log 2 by exact log_pow 2 k.2, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (short k hk) (log_nonneg (by norm_num))
    have bound := gcdLog _ logM
    have pow : M k.1*sqrt (M k.2)=dyad ((k.1:ℝ)+(k.2:ℝ)/2) := by
      rw [sqrt_eq_rpow,←rpow_one (M k.1),mprod]
      congr 1
      ring
    unfold D
    calc
      _ = (10.05*sqrt (2*(4+log (M k.2)/2))/r) * (M k.1*sqrt (M k.2)) := by ring
      _ ≤ _ := by
        rw [pow]
        simpa only [mul_assoc] using (mul_le_mul_of_nonneg_right
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left bound
            (show (0:ℝ) ≤ 10.05 by norm_num)) rp.le) (dpos _).le)
  have geom := marked_degree_moment T (U:=w*h) (B:=(14/29)*h)
    (by positivity) (fun k hk => by linarith only [marked k hk]) short
  have ratio : dyad ((14/29)*h)/r ≤ dyad (-(1/58:ℝ)*h)/0.4851 := by
    refine (div_le_div_of_nonneg_left (dpos _).le (mul_pos (by norm_num) (dpos _)) rad).trans_eq ?_
    rw [div_eq_mul_inv,mul_inv_rev,←dneg,←mul_assoc,←dadd,div_eq_mul_inv]
    congr 2
    ring
  calc
    _ ≤ ∑ k∈T,(10.05*C/r)*dyad ((k.1:ℝ)+(k.2:ℝ)/2) := sum_le_sum box
    _ = (10.05*C/r)*∑ k∈T,dyad ((k.1:ℝ)+(k.2:ℝ)/2) := by rw [mul_sum]
    _ ≤ (10.05*C/r)*(2*(w*h+1)*dyad ((14/29)*h)) :=
      mul_le_mul_of_nonneg_left geom (by positivity)
    _ = (10.05*C*2*(w*h+1))*(dyad ((14/29)*h)/r) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left ratio (by positivity)).trans_eq (by ring)

private theorem eta_cap {b h : ℝ} (boundary : 0.4444 ≤ b) (height : 1230 ≤ h) :
    eta b (h*log 2) ≤ 0.036364 := by
  have logLo : 852.571 ≤ h*log 2 := by
    nlinarith only [log_two_gt_d9,
      mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ)≤2))]
  have prodLo : (0.4444:ℝ)*852.571 ≤ b*(h*log 2) :=
    mul_le_mul boundary logLo (by norm_num) (by linarith only [boundary])
  apply (sqrt_le_iff).mpr
  constructor
  · norm_num
  · exact (div_le_div_of_nonneg_left (by norm_num) (by norm_num) prodLo).trans (by norm_num)

theorem high_payment (T : Finset (ℕ×ℕ)) (S : (ℕ×ℕ) → ℝ)
    {b h r V0 : ℝ} (boundary : 0.4444 ≤ b) (height : 1230 ≤ h)
    (rad : 0.4851*dyad (h/2) ≤ r)
    (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (degree : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k∈T, (k.2:ℝ) ≤ shortCut*h)
    (weighted : ∀ k∈T, 2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h)
    (box_price : ∀ k∈T, S k ≤ 0.065*(r/2*eta b (h*log 2)*
      (D r k/2+3*V h r k))) :
    (∑ k∈T,S k) ≤ 0.00156645*(r*V0) := by
  let y := h/1230
  let C := 8.5681*y
  let A := (10.05*C/0.4851)*(shortCut*h+1)*dyad (-(1/58:ℝ)*h)
  let B := 1400*(h+1)^2*dyad (-0.040625*h)
  have h0 : 0 ≤ h := by linarith only [height]
  have lp : 0 < h*log 2 := mul_pos (by linarith only [height]) (log_pos (by norm_num))
  have rp : 0 < r := (mul_pos (by norm_num) (dpos _)).trans_le rad
  have y1 : 1 ≤ y := (one_le_div (by norm_num : (0:ℝ)<1230)).mpr height
  have y0 := zero_le_one.trans y1
  have C0 : 0 ≤ C := by dsimp [C]; positivity
  have Lcap : h*log 2 ≤ 852.572*y := by
    have upper := mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le h0
    unfold y
    linarith only [upper,h0]
  have gcdLog (v : ℝ) (cap : v ≤ shortCut*(h*log 2)) :
      sqrt (2*(4+v/2)) ≤ C := by
    have vCap := cap.trans (mul_le_mul_of_nonneg_left Lcap (by norm_num [shortCut]))
    apply (sqrt_le_iff).mpr
    refine ⟨C0,?_⟩
    have sq : y ≤ y^2 := by nlinarith only [mul_nonneg y0 (sub_nonneg.mpr y1)]
    dsimp [C]
    norm_num only [shortCut] at vCap
    nlinarith only [vCap,y1,sq,mul_nonneg y0 y0]
  have d := diagonal_sum T h0 C0 (by norm_num [shortCut]) rad gcdLog short weighted
  have v := nonzero_sum T h0 rad (by norm_num [shortCut]) degree short
  have weights : (∑ k∈T,(D r k/2+3*V h r k)) ≤ 2*(A/2+3*B) := by
    simp only [sum_add_distrib, ← sum_div, ← mul_sum]
    change _ ≤ 2*A at d
    change _ ≤ 2*B at v
    linarith only [d,v]
  have η := eta_cap boundary height
  have rows : shortCut*h+1 ≤ 95.36314*y := by
    dsimp [shortCut,y]
    linarith only [height]
  have size : h+1 ≤ 1231*y := by dsimp [y]; linarith only [height]
  have decay (a : ℝ) (fast : 3/1230 ≤ a*log 2) :
      y^3*dyad (-a*h) ≤ dyad (-a*1230) := by
    apply FeeWeightedInverse.anchored (by norm_num) height 3
    nlinarith only [fast]
  have da0 : dyad (-(1/58:ℝ)*1230) ≤ 0.000000413134 :=
    dyad_bound (-21.20689) 0.000000413134 (by norm_num)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have da := (decay (1/58) (by linarith only [Real.log_two_gt_d9])).trans da0
  have db0 : dyad (-0.040625*1230) ≤ 1/(2:ℝ)^49 := by
    calc
      _ ≤ dyad (-(49:ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      _ = _ := by unfold dyad; rw [rpow_neg (by norm_num : (0:ℝ)≤2),one_div]; norm_num
  have db := (decay 0.040625 (by linarith only [Real.log_two_gt_d9])).trans db0
  have price : (h*log 2)*0.065*eta b (h*log 2)*(A/2+3*B) ≤
      0.00156645*(0.56/0.124) := by
    have Aeq : A/2 = (10.05*(8.5681*y)/0.4851/2)*
        (shortCut*h+1)*dyad (-(1/58:ℝ)*h) := by dsimp [A,C]; ring
    have Beq : 3*B = 4200*(h+1)^2*dyad (-0.040625*h) := by dsimp [B]; ring
    have head : (h*log 2)*0.065*eta b (h*log 2) ≤ (852.572*y)*0.065*0.036364 :=
      mul_le_mul (mul_le_mul_of_nonneg_right Lcap (by norm_num)) η (sqrt_nonneg _) (by positivity)
    have main : A/2 ≤ (10.05*(8.5681*y)/0.4851/2)*
        (95.36314*y)*dyad (-(1/58:ℝ)*h) := by
      rw [Aeq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rows (by positivity)) (dpos _).le
    have tail : 3*B ≤ 4200*(1231*y)^2*dyad (-0.040625*h) := by
      rw [Beq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) size 2) (by norm_num)) (dpos _).le
    have small0 : 0 ≤ A/2+3*B := by
      rw [Aeq,Beq]
      exact add_nonneg (mul_nonneg (by positivity) (dpos _).le)
        (mul_nonneg (by positivity) (dpos _).le)
    calc
      _ ≤ ((852.572*y)*0.065*0.036364) *
          ((10.05*(8.5681*y)/0.4851/2)*(95.36314*y)*dyad (-(1/58:ℝ)*h) +
            4200*(1231*y)^2*dyad (-0.040625*h)) :=
        mul_le_mul head (add_le_add main tail) small0 (by positivity)
      _ = (852.572*0.065*0.036364*10.05*8.5681/0.4851/2*95.36314)*
            (y^3*dyad (-(1/58:ℝ)*h)) +
          (852.572*0.065*0.036364*4200*1231^2)*(y^3*dyad (-0.040625*h)) := by ring
      _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left da (by norm_num))
        (mul_le_mul_of_nonneg_left db (by norm_num))).trans (by norm_num)
  calc
    _ ≤ (0.065*(r/2*eta b (h*log 2)))*(∑ k∈T,(D r k/2+3*V h r k)) := by
      rw [mul_sum]
      exact sum_le_sum fun k hk => (box_price k hk).trans_eq (by ring)
    _ ≤ (0.065*(r/2*eta b (h*log 2)))*(2*(A/2+3*B)) :=
      mul_le_mul_of_nonneg_left weights (by unfold eta; positivity)
    _ = (r/(h*log 2))*((h*log 2)*0.065*eta b (h*log 2)*(A/2+3*B)) := by field_simp [lp.ne']
    _ ≤ (r/(h*log 2))*(0.00156645*(0.56/0.124)) := mul_le_mul_of_nonneg_left price (by positivity)
    _ = 0.00156645*(r*(0.56/(0.124*(h*log 2)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume rp.le) (by norm_num)

#print axioms high_payment

end
end OppermannP2.PureMarkRay1230
