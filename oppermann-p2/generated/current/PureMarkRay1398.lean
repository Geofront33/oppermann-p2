import PureMarkBox1398
import Batteries.Tactic.OpenPrivate

/-! Sum the improved pure-mark price directly over arbitrary occupied boxes.
Only the two support caps and the physical radius are used. -/
namespace OppermannP2.PureMarkRay1398

open Real Finset PrefixPureRay PrefixCrossedConstantsAudit MonotoneHighMarkBoxAudit
open private dyad dpos diameter_cap small_inv
  from OppermannP2.Analytic.HeadTail.PrefixPureGeometryAudit
open private geometric_price small_pos eta_of_floor gcd_log_at_anchor exp_minor
  from OppermannP2.Analytic.HeadTail.MonotoneHighMarkScalar1500Audit

noncomputable section

private theorem nonzero_sum (T : Finset (ℕ×ℕ)) {h r : ℝ} (h0 : 0 ≤ h)
    (rad : 0.4851*dyad (h/2) ≤ r)
    (degree : ∀ k ∈ T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k ∈ T, (k.2:ℝ) ≤ 0.075*h) :
    (∑ k∈T,V h r k) ≤ 2*(1400*(h+1)^2*dyad (-0.040625*h)) := by
  calc
    _ ≤ ∑ _ ∈ T, (1248+1360)*dyad (-0.040625*h) := by
      apply sum_le_sum
      intro k hk
      have coarse : (k.2:ℝ) ≤ 0.0875*h := by linarith only [short k hk,h0]
      exact (add_le_add (small_inv rad _ _ (degree k hk) coarse)
        (small_pos h0 rad _ _ (degree k hk) coarse)).trans_eq (by ring)
    _ = (T.card:ℝ)*((1248+1360)*dyad (-0.040625*h)) := by simp
    _ ≤ (h+1)^2*((1248+1360)*dyad (-0.040625*h)) :=
      mul_le_mul_of_nonneg_right (diameter_cap T h0 degree)
        (mul_nonneg (by norm_num) (dpos _).le)
    _ ≤ _ := by
      nlinarith only [mul_nonneg (sq_nonneg (h+1)) (dpos (-0.040625*h)).le]

private theorem cubic_decay {h a : ℝ} (hmin : 1398 ≤ h) (fast : 3/1398 ≤ a*log 2) :
    (h/1398)^3*dyad (-a*h) ≤ dyad (-a*1398) := by
  have z : 0 ≤ h/1398 := by positivity [show 0 ≤ h by linarith only [hmin]]
  have ex : h/1398 ≤ exp ((h-1398)/1398) := by
    linarith only [add_one_le_exp ((h-1398)/1398)]
  have p := pow_le_pow_left₀ z ex 3
  rw [← exp_nat_mul] at p
  unfold dyad
  rw [rpow_def_of_pos (by norm_num : (0:ℝ) < 2),
    rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_right p (exp_nonneg _)).trans ?_
  rw [← exp_add]
  apply exp_le_exp.mpr
  have good := mul_nonneg (sub_nonneg.mpr fast) (sub_nonneg.mpr hmin)
  have lin : (3:ℝ)*((h-1398)/1398) = (3/1398)*(h-1398) := by ring
  norm_num only [Nat.cast_ofNat] at *
  nlinarith only [good,lin]

private theorem base_diag : dyad (-(1/58:ℝ)*1398) ≤ 1/(2:ℝ)^24 := by
  unfold dyad
  calc
    _ ≤ (2:ℝ)^(-(24:ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = _ := by rw [rpow_neg (by norm_num : (0:ℝ) ≤ 2), one_div]; norm_num

private theorem price_at_anchor {h : ℝ} (height : 1398 ≤ h) :
    let y := h/1398
    (h*log 2)*0.063*highPrimeEta (h*log 2) *
      ((10.05*(9*y)/0.4851/2)*(0.075*h+1)*dyad (-(1/58:ℝ)*h) +
        4200*(h+1)^2*dyad (-0.040625*h)) ≤ 0.0004*(0.56/0.124) := by
  intro y
  have h0 : 0 ≤ h := by linarith only [height]
  have y1 : 1 ≤ y := (one_le_div (by norm_num)).mpr height
  have y0 := zero_le_one.trans y1
  have heq : h = 1398*y := by dsimp [y]; ring
  have Hcap : (1398:ℝ)*log 2 ≤ 970 := by linarith only [log_two_lt_d9]
  have upperL : h*log 2 ≤ 970*y := by
    rw [heq, mul_right_comm]
    exact mul_le_mul_of_nonneg_right Hcap y0
  have lowerL : (968:ℝ) ≤ h*log 2 := by
    linarith only [mul_le_mul_of_nonneg_right height (log_nonneg (by norm_num : (1:ℝ) ≤ 2)),
      log_two_gt_d9]
  have ecap := eta_of_floor (E:=0.0488) (by norm_num : (0:ℝ) < 968) lowerL
    (by norm_num) (by norm_num)
  have rows : 0.075*h+1 ≤ 106*y := by nlinarith only [heq,y1]
  have size : h+1 ≤ 1399*y := by nlinarith only [heq,y1]
  have sq := pow_le_pow_left₀ (show 0 ≤ h+1 by positivity) size 2
  have a := (cubic_decay (a:=1/58) height (by linarith only [log_two_gt_d9])).trans base_diag
  have b := (cubic_decay (a:=0.040625) height (by linarith only [log_two_gt_d9])).trans
    (exp_minor (H:=1398) (d:=56) (by norm_num))
  have pre : (h*log 2)*0.063*highPrimeEta (h*log 2) ≤ (970*y)*0.063*0.0488 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_right upperL (by norm_num)) ecap
      (sqrt_nonneg _) (by positivity)
  have p1 : (10.05*(9*y)/0.4851/2)*(0.075*h+1)*dyad (-(1/58:ℝ)*h) ≤
      (10.05*(9*y)/0.4851/2)*(106*y)*dyad (-(1/58:ℝ)*h) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rows (by positivity)) (dpos _).le
  have p2 : 4200*(h+1)^2*dyad (-0.040625*h) ≤
      4200*(1399*y)^2*dyad (-0.040625*h) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sq (by norm_num)) (dpos _).le
  have a0 := (dpos (-(1/58:ℝ)*h)).le
  have b0 := (dpos (-0.040625*h)).le
  calc
    _ ≤ ((970*y)*0.063*0.0488) *
        ((10.05*(9*y)/0.4851/2)*(106*y)*dyad (-(1/58:ℝ)*h) +
          4200*(1399*y)^2*dyad (-0.040625*h)) :=
          mul_le_mul pre (add_le_add p1 p2) (by positivity) (by positivity)
    _ = (970*0.063*0.0488*10.05*9/0.4851/2*106)*(y^3*dyad (-(1/58:ℝ)*h)) +
        (970*0.063*0.0488*4200*1399^2)*(y^3*dyad (-0.040625*h)) := by ring
    _ ≤ _ := (add_le_add (mul_le_mul_of_nonneg_left a (by norm_num))
      (mul_le_mul_of_nonneg_left b (by norm_num))).trans (by norm_num)

theorem high_payment (T : Finset (ℕ×ℕ)) (S : (ℕ×ℕ) → ℝ)
    {h r V0 : ℝ} (height : 1398 ≤ h)
    (rad : 0.4851*dyad (h/2) ≤ r)
    (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (degree : ∀ k∈T, (k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k∈T, (k.2:ℝ) ≤ 0.075*h)
    (weighted : ∀ k∈T, 2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h)
    (box_price : ∀ k∈T, S k ≤ 0.063*(r/2*highPrimeEta (h*log 2)*
      (D r k/2+3*V h r k))) :
    (∑ k∈T,S k) ≤ 0.0004*(r*V0) := by
  have h0 : 0 ≤ h := by linarith only [height]
  have lp : 0 < h*log 2 := mul_pos (by linarith only [height]) (log_pos (by norm_num))
  have rp : 0 < r := (mul_pos (by norm_num) (dpos _)).trans_le rad
  let G := 9*(h/1398)
  let A := (10.05*G/0.4851)*(0.075*h+1)*dyad (-(1/58:ℝ)*h)
  let B := 1400*(h+1)^2*dyad (-0.040625*h)
  have G0 : 0 ≤ G := by dsimp [G]; positivity
  have Ccap : (1398:ℝ)*log 2 ≤ 970 := by linarith only [log_two_lt_d9]
  have gcdLog (v : ℝ) (vCap : v ≤ 0.075*(h*log 2)) :=
    gcd_log_at_anchor (by norm_num) height Ccap (G:=9) (by norm_num) (by norm_num) vCap
  have combined := geometric_price T h0 G0 gcdLog rad degree short weighted
  have v := nonzero_sum T h0 rad degree short
  have weights :
      (∑ k∈T,(D r k/2+3*V h r k)) ≤ 2*(A/2+3*B) := by
    simp only [sum_add_distrib, ← sum_div, ← mul_sum] at combined ⊢
    change _ ≤ 2*(A+B) at combined
    change _ ≤ 2*B at v
    linarith only [combined,v]
  have price : (h*log 2)*0.063*highPrimeEta (h*log 2)*(A/2+3*B) ≤
      0.0004*(0.56/0.124) := by
    have eq : A/2+3*B =
        (10.05*(9*(h/1398))/0.4851/2)*(0.075*h+1)*dyad (-(1/58:ℝ)*h)+
          4200*(h+1)^2*dyad (-0.040625*h) := by dsimp [A,B,G]; ring
    rw [eq]
    exact price_at_anchor height
  calc
    _ ≤ (0.063*(r/2*highPrimeEta (h*log 2)))*(∑ k∈T,(D r k/2+3*V h r k)) := by
      rw [mul_sum]
      exact sum_le_sum fun k hk => (box_price k hk).trans_eq (by ring)
    _ ≤ (0.063*(r/2*highPrimeEta (h*log 2)))*(2*(A/2+3*B)) :=
      mul_le_mul_of_nonneg_left weights (by unfold highPrimeEta; positivity)
    _ = (r/(h*log 2))*((h*log 2)*0.063*highPrimeEta (h*log 2)*(A/2+3*B)) := by
      field_simp [lp.ne']
    _ ≤ (r/(h*log 2))*(0.0004*(0.56/0.124)) := mul_le_mul_of_nonneg_left price (by positivity)
    _ = 0.0004*(r*(0.56/(0.124*(h*log 2)))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume rp.le) (by norm_num)

#print axioms high_payment

end
end OppermannP2.PureMarkRay1398
