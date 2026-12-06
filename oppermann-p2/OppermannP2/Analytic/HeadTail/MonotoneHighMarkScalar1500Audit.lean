import OppermannP2.Analytic.HeadTail.MonotoneHighMarkBoxAudit
import OppermannP2.Analytic.HeadTail.PrefixPureGeometryAudit
import Batteries.Tactic.OpenPrivate

/-! Uniform dyadic high-mark prices anchored at heights 1442 and 1500.
The short axis uses the marked degree and the high cutoff. -/

namespace OppermannP2.MonotoneHighMarkScalar1500Audit

open Finset Real PrefixPurePrice PrefixPureRay MonotoneHighMarkBoxAudit
open private M dyad dpos dmono dadd dneg mpos mprod upper_inverse_rpow
  strength_pos coefficient_root small_inv diameter_cap from OppermannP2.Analytic.HeadTail.PrefixPureGeometryAudit

noncomputable section

theorem height_log_at_1500 {h : ℝ} (height : 1500 ≤ h) :
    1039 ≤ h*log 2 ∧ h*log 2 ≤ 1040*(h/1500) := by
  have h0 : 0 ≤ h := by linarith only [height]
  have ln0 : 0 ≤ log (2:ℝ) := log_nonneg (by norm_num)
  have lo := mul_le_mul_of_nonneg_right height ln0
  have hi := mul_le_mul_of_nonneg_left log_two_lt_d9.le h0
  constructor
  · nlinarith only [lo, log_two_gt_d9]
  · nlinarith only [hi,h0]

private theorem small_pos {h r : ℝ} (hp : 0 ≤ h) (rad : (0.4851:ℝ)*dyad (h/2) ≤ r)
    (i j : ℕ) (degree : (i:ℝ)+j ≤ 0.55*h) (short : (j:ℝ) ≤ 0.0875*h) :
    34*sqrt (32*sqrt 2)*(dyad h/2)^(1/4:ℝ)*M i^(1/2:ℝ)*M j/r^(5/4:ℝ) ≤ 1360*dyad (-0.040625*h) := by
  have cr : sqrt (32*sqrt (2:ℝ)) ≤ 8 := coefficient_root _ (by
    have s : sqrt (2:ℝ) ≤ 2 := (sqrt_le_iff).2 (by norm_num)
    linarith only [s])
  have cap : ((0.4851:ℝ)^(5/4:ℝ))⁻¹ ≤ 5 := by
    have rpow : (0.4851:ℝ)^2 ≤ (0.4851:ℝ)^(5/4:ℝ) := by
      rw [←rpow_natCast]
      exact rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
    exact (inv_anti₀ (by norm_num) rpow).trans (by norm_num)
  have rr := upper_inverse_rpow rad (s:=5/4) (by norm_num) cap
  have rowLimit : M i ^ (1/2:ℝ)*M j ≤ dyad (0.31875*h) := by
    rw [←rpow_one (M j),mprod]
    exact dmono (by linarith only [degree,short])
  have paired := mul_le_mul (strength_pos (h:=h)) rowLimit (mul_nonneg (rpow_nonneg (mpos _).le _) (mpos _).le) (dpos _).le
  have rp : 0 < r := (mul_pos (by norm_num) (dpos _)).trans_le rad
  have joined := mul_le_mul paired rr (by positivity) (mul_nonneg (dpos _).le (dpos _).le)
  calc
    _ = (34*sqrt (32*sqrt 2))*(((dyad h/2)^(1/4:ℝ)*(M i^(1/2:ℝ)*M j))*(r^(5/4:ℝ))⁻¹) := by ring
    _ ≤ (34*8)*((dyad (h/4)*dyad (0.31875*h))*(5*dyad (-(5/4:ℝ)*h/2))) :=
      mul_le_mul (mul_le_mul_of_nonneg_left cr (by norm_num)) joined (by unfold dyad M; positivity) (by norm_num)
    _ = 1360*dyad (-0.05625*h) := by
      rw [←dadd]
      calc
        _ = 1360*(dyad (h/4+0.31875*h)*dyad (-(5/4:ℝ)*h/2)) := by ring
        _ = _ := by rw [←dadd]; congr 2; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (dmono (by linarith only [hp] :
      -0.05625*h ≤ -0.040625*h)) (by norm_num)

private theorem geometric_price (T : Finset (ℕ×ℕ)) {h r G : ℝ} (h0 : 0 ≤ h)
    (G0 : 0 ≤ G) (gcdLog : ∀ v ≤ 0.075*(h*log 2), sqrt (2*(4+v/2)) ≤ G)
    (rad : (0.4851:ℝ)*dyad (h/2) ≤ r)
    (degree : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h) (short : ∀ k∈T,(k.2:ℝ) ≤ 0.075*h)
    (marked : ∀ k∈T,2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h) :
    (∑ k∈T,(D r k+V h r k)) ≤ 2*((10.05*G/0.4851)*(0.075*h+1)*dyad (-(1/58:ℝ)*h)+
        1400*(h+1)^2*dyad (-0.040625*h)) := by
  have rp : 0 < r := (mul_pos (by norm_num) (dpos _)).trans_le rad
  have D_mark :
      (∑ k∈T,D r k) ≤ 2*((10.05*G/0.4851)*(0.075*h+1)*dyad (-(1/58:ℝ)*h)) := by
    have p (k) (hk : k∈T) :
        D r k ≤ (10.05*G/r)*dyad ((k.1:ℝ)+(k.2:ℝ)/2) := by
      have logM : log (M k.2) ≤ 0.075*(h*log 2) := by
        rw [show log (M k.2)=(k.2:ℝ)*log 2 by exact log_pow 2 k.2, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (short k hk) (log_nonneg (by norm_num))
      have cap := gcdLog _ logM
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
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left cap (show (0:ℝ) ≤ 10.05 by norm_num)) rp.le) (dpos _).le)
    have geom := marked_degree_moment T (U:=0.075*h) (B:=(14/29)*h)
      (by positivity) (fun k hk => by linarith only [marked k hk]) short
    have ratio : dyad ((14/29)*h)/r ≤ dyad (-(1/58:ℝ)*h)/0.4851 := by
      refine (div_le_div_of_nonneg_left (dpos _).le (mul_pos (by norm_num) (dpos _)) rad).trans_eq ?_
      rw [div_eq_mul_inv,mul_inv_rev,←dneg,←mul_assoc,←dadd,div_eq_mul_inv]
      congr 2
      ring
    calc
      _ ≤ ∑ k∈T,(10.05*G/r)*dyad ((k.1:ℝ)+(k.2:ℝ)/2) := sum_le_sum p
      _ = (10.05*G/r)*∑ k∈T,dyad ((k.1:ℝ)+(k.2:ℝ)/2) := by rw [mul_sum]
      _ ≤ (10.05*G/r)*(2*(0.075*h+1)*dyad ((14/29)*h)) :=
        mul_le_mul_of_nonneg_left geom (by positivity)
      _ = (10.05*G*2*(0.075*h+1))*(dyad ((14/29)*h)/r) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left ratio (by positivity)).trans_eq (by ring)
  have nonzero :
      (∑ k∈T,V h r k) ≤ 2*(1400*(h+1)^2*dyad (-0.040625*h)) := by
    calc
      _ ≤ ∑ _ ∈T,(1248+1360)*dyad (-0.040625*h) := by
        apply sum_le_sum
        intro k hk
        have coarse : (k.2:ℝ) ≤ 0.0875*h := by linarith only [short k hk,h0]
        exact (add_le_add (small_inv rad _ _ (degree k hk) coarse)
          (small_pos h0 rad _ _ (degree k hk) coarse)).trans_eq (by ring)
      _ = (T.card:ℝ)*((1248+1360)*dyad (-0.040625*h)) := by simp
      _ ≤ (h+1)^2*((1248+1360)*dyad (-0.040625*h)) :=
        mul_le_mul_of_nonneg_right (diameter_cap T h0 degree) (mul_nonneg (by norm_num) (dpos _).le)
      _ ≤ _ := by
        have sc := mul_nonneg (sq_nonneg (h+1)) (dpos (-0.040625*h)).le
        nlinarith only [sc]
  rw [sum_add_distrib]
  exact (add_le_add D_mark nonzero).trans_eq (by ring)

private theorem anchored_decay {h H rate : ℝ} (Hmin : 1442 ≤ H) (height : H ≤ h) (decay : rate ≤ -0.0125)
    (power : ℕ) (bound : power ≤ 4) :
    (h/H)^power*(2:ℝ)^(rate*h) ≤ (2:ℝ)^(rate*H) := by
  have Hp : 0 < H := by linarith only [Hmin]
  have l2 : 0 < log (2:ℝ) := log_pos (by norm_num)
  have h1 : 0 ≤ h/H := div_nonneg (by linarith only [height, Hmin]) Hp.le
  have step : h/H ≤ exp ((h-H)/H) := by
    calc
      h/H = (h-H)/H+1 := by field_simp [Hp.ne']; ring
      _ ≤ _ := add_one_le_exp _
  have pow := pow_le_pow_left₀ h1 step power
  rw [←exp_nat_mul] at pow
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2),rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  refine (mul_le_mul_of_nonneg_right pow (exp_pos _).le).trans ?_
  rw [←exp_add]
  apply exp_le_exp.mpr
  have p4 : (power:ℝ) ≤ 4 := by exact_mod_cast bound
  have rapidly : (power:ℝ)/H+log (2:ℝ)*rate ≤ 0 := by
    have d := mul_le_mul_of_nonneg_left decay l2.le
    have frac : (power:ℝ)/H ≤ 4/1442 := (div_le_div_of_nonneg_right p4 Hp.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) Hmin)
    linarith only [frac,d,log_two_gt_d9]
  have faster := mul_nonpos_of_nonpos_of_nonneg rapidly (sub_nonneg.mpr height)
  have divCancel : ((power:ℝ)/H)*(h-H) = (power:ℝ)*((h-H)/H) := by ring
  nlinarith only [faster,divCancel]

private theorem exp_diag {H : ℝ} {d : ℕ} (cut : (d:ℝ)+6/7 ≤ H/58) :
    (2:ℝ)^(-((1:ℝ)/58)*H) ≤ 0.553/(2:ℝ)^d := by
  have power : (2:ℝ)^(-(6/7:ℝ)) ≤ 0.553 := by
    apply le_of_pow_le_pow_left₀ (n:=7) (by decide) (by norm_num)
    rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤2)]
    rw [show (-(6/7:ℝ))*((7:ℕ):ℝ) = -6 by norm_num, rpow_neg (by norm_num : (0:ℝ)≤2)]
    rw [show (6:ℝ)=((6:ℕ):ℝ) by norm_num,rpow_natCast]
    norm_num
  calc
    _ ≤ (2:ℝ)^(-(d:ℝ)+(-(6/7:ℝ))) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [cut])
    _ = (2:ℝ)^(-(6/7:ℝ))/(2:ℝ)^d := by
      rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right power (by positivity)

private theorem exp_minor {H : ℝ} {d : ℕ} (cut : (d:ℝ) ≤ 0.040625*H) :
    (2:ℝ)^(-(0.040625:ℝ)*H) ≤ 1/(2:ℝ)^d := by
  calc
    _ ≤ (2:ℝ)^(-(d:ℝ)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [cut])
    _ = _ := by rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,one_div]


private def scalar (h G : ℝ) : ℝ :=
  (h*log 2)*0.063*highPrimeEta (h*log 2) *
    ((10.05*G/0.4851)*(0.075*h+1)*(2:ℝ)^(-(1/58:ℝ)*h) +
      1400*(h+1)^2*(2:ℝ)^(-(0.040625:ℝ)*h))

private theorem eta_of_floor {L C E : ℝ} (cp : 0 < C) (lower : C ≤ L)
    (e0 : 0 ≤ E) (fee : 1.02/(0.444*C) ≤ E^2) : highPrimeEta L ≤ E := by
  unfold highPrimeEta
  apply (sqrt_le_iff).2
  refine ⟨e0, ?_⟩
  exact (div_le_div_of_nonneg_left (by norm_num) (by positivity)
    (mul_le_mul_of_nonneg_left lower (by norm_num))).trans fee

/-- All endpoint arithmetic is confined to one input; no partition in height. -/
private theorem scalar_at_anchor {h H C E G R A B cost : ℝ}
    (Hmin : 1442 ≤ H) (height : H ≤ h)
    (Ccap : H*log 2 ≤ C) (etaCap : highPrimeEta (h*log 2) ≤ E)
    (G0 : 0 ≤ G) (Rcap : 0.075*H+1 ≤ R)
    (diag : (2:ℝ)^(-((1:ℝ)/58)*H) ≤ A) (minor : (2:ℝ)^(-(0.040625:ℝ)*H) ≤ B)
    (fee : (C*0.063*E*10.05*G*R/0.4851)*A +
      (C*0.063*E*1400*(H+1)^2)*B ≤ cost) :
    scalar h (G*(h/H)) ≤ cost := by
  let y := h/H
  have Hp : 0 < H := by linarith only [Hmin]
  have y1 : 1 ≤ y := (one_le_div Hp).mpr height
  have y0 : 0 ≤ y := zero_le_one.trans y1
  have hEq : h = H*y := by dsimp [y]; field_simp [Hp.ne']
  have LC : h*log 2 ≤ C*y := by
    rw [hEq]
    convert mul_le_mul_of_nonneg_right Ccap y0 using 1
    ring
  have rowLimit : 0.075*h+1 ≤ R*y := by
    calc
      _ ≤ (0.075*H+1)*y := by nlinarith only [hEq,y1]
      _ ≤ _ := mul_le_mul_of_nonneg_right Rcap y0
  have boxes : h+1 ≤ (H+1)*y := by nlinarith only [hEq,y1]
  have h0 : 0 ≤ h := Hp.le.trans height
  have boxSq := pow_le_pow_left₀ (show 0≤h+1 by positivity) boxes 2
  have eta0 : 0 ≤ highPrimeEta (h*log 2) := sqrt_nonneg _
  have E0 := eta0.trans etaCap
  have C0 : 0 ≤ C := (mul_nonneg Hp.le (log_nonneg (by norm_num))).trans Ccap
  have R0 : 0 ≤ R := (show 0 ≤ 0.075*H+1 by positivity).trans Rcap
  have growth := mul_le_mul (mul_le_mul_of_nonneg_right LC (show (0:ℝ)≤0.063 by norm_num))
    etaCap eta0 (by positivity)
  have dg : y^3*(2:ℝ)^(-((1:ℝ)/58)*h) ≤ A := by
    have bound := anchored_decay Hmin height (rate:=-1/58) (by norm_num) 3 (by decide)
    exact (by simpa only [y,neg_div] using bound : y^3*(2:ℝ)^(-((1:ℝ)/58)*h) ≤ _).trans diag
  have ming := (anchored_decay Hmin height (rate:=-0.040625) (by norm_num) 3 (by decide)).trans minor
  have D0 : 0≤(10.05*G/0.4851)*y*(0.075*h+1)*(2:ℝ)^(-((1:ℝ)/58)*h) := by positivity
  have N0 : 0≤1400*(h+1)^2*(2:ℝ)^(-(0.040625:ℝ)*h) := by positivity
  have first := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left rowLimit (show 0≤(10.05*G/0.4851)*y by positivity))
    (show 0≤(2:ℝ)^(-((1:ℝ)/58)*h) by positivity)
  have second := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left boxSq (show 0≤(1400:ℝ) by norm_num))
    (show 0≤(2:ℝ)^(-(0.040625:ℝ)*h) by positivity)
  calc
    scalar h (G*(h/H)) =
        (h*log 2)*0.063*highPrimeEta (h*log 2) *
          ((10.05*G/0.4851)*y*(0.075*h+1)*(2:ℝ)^(-(1/58:ℝ)*h) +
            1400*(h+1)^2*(2:ℝ)^(-(0.040625:ℝ)*h)) := by unfold scalar y; ring
    _ ≤ ((C*y)*0.063*E) *
        (((10.05*G/0.4851)*y*(R*y)*(2:ℝ)^(-((1:ℝ)/58)*h)) +
          1400*((H+1)*y)^2*(2:ℝ)^(-(0.040625:ℝ)*h)) :=
      mul_le_mul growth (add_le_add first second) (add_nonneg D0 N0) (by positivity)
    _ = (C*0.063*E*10.05*G*R/0.4851)*(y^3*(2:ℝ)^(-((1:ℝ)/58)*h)) +
        (C*0.063*E*1400*(H+1)^2)*(y^3*(2:ℝ)^(-(0.040625:ℝ)*h)) := by ring
    _ ≤ _ := (add_le_add
      (mul_le_mul_of_nonneg_left dg (by positivity))
      (mul_le_mul_of_nonneg_left ming (by positivity))).trans fee

private theorem gcd_log_at_anchor {h H C G v : ℝ} (Hp : 0 < H) (height : H ≤ h)
    (Ccap : H*log 2 ≤ C) (G0 : 0 ≤ G)
    (gcdCap : 8+0.075*C ≤ G^2) (short : v ≤ 0.075*(h*log 2)) :
    sqrt (2*(4+v/2)) ≤ G*(h/H) := by
  let y := h/H
  have y1 : 1 ≤ y := (one_le_div Hp).mpr height
  have y0 := zero_le_one.trans y1
  have hy : h = H*y := by dsimp [y]; field_simp [Hp.ne']
  have Lcap : h*log 2 ≤ C*y := by
    rw [hy]
    convert mul_le_mul_of_nonneg_right Ccap y0 using 1
    ring
  have grow : y ≤ y^2 := by nlinarith only [mul_nonneg y0 (sub_nonneg.mpr y1)]
  apply (sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ (8+0.075*C)*y := by nlinarith only [mul_le_mul_of_nonneg_left Lcap (show 0≤(0.075:ℝ) by norm_num), short,y1]
    _ ≤ G^2*y := mul_le_mul_of_nonneg_right gcdCap y0
    _ ≤ (G*y)^2 := (mul_le_mul_of_nonneg_left grow (sq_nonneg G)).trans_eq (by ring)

private theorem high_payment (T : Finset (ℕ×ℕ)) (S : (ℕ×ℕ) → ℝ)
    {h r V0 G cost : ℝ} (h0 : 0 ≤ h) (lp : 0 < h*log 2) (G0 : 0 ≤ G) (cost0 : 0 ≤ cost)
    (gcdLog : ∀ v ≤ 0.075*(h*log 2), sqrt (2*(4+v/2)) ≤ G)
    (paid : scalar h G ≤ cost*(0.56/0.124))
    (rad : 0.4851*(2:ℝ)^(h/2) ≤ r)
    (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (degree : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k∈T,(k.2:ℝ) ≤ 0.075*h)
    (marked : ∀ k∈T,2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h)
    (box_price : ∀ k∈T,S k ≤ 0.063 * (r/2 * highPrimeEta (h*log 2) * (D r k+V h r k))) :
    (∑ k∈T,S k) ≤ cost*(r*V0) := by
  let L := h*log 2
  have rp : 0 < r := (show 0 < 0.4851*(2:ℝ)^(h/2) by positivity).trans_le rad
  let g := (10.05*G/0.4851)*(0.075*h+1)*(2:ℝ)^(-(1/58:ℝ)*h)+
    1400*(h+1)^2*(2:ℝ)^(-(0.040625:ℝ)*h)
  have bound := geometric_price T h0 G0 gcdLog rad degree short marked
  calc
    _ ≤ (0.063 * (r/2 * highPrimeEta L)) * (∑ k∈T,(D r k+V h r k)) := by
      rw [mul_sum]
      exact sum_le_sum fun k hk => (box_price k hk).trans_eq (by ring)
    _ ≤ (0.063 * (r/2 * highPrimeEta L)) * (2*g) :=
      mul_le_mul_of_nonneg_left bound (by unfold highPrimeEta; positivity)
    _ = (r/L)*scalar h G := by
      unfold scalar
      change 0.063 * (r/2*highPrimeEta L) * (2*g) = (r/L)*(L*0.063*highPrimeEta L*g)
      rw [show (r/L)*(L*0.063*highPrimeEta L*g) =
        (r/L*L)*(0.063*highPrimeEta L*g) by ring, div_mul_cancel₀ r lp.ne']
      ring
    _ ≤ (r/L)*(cost*(0.56/0.124)) := mul_le_mul_of_nonneg_left paid (by positivity)
    _ = cost*(r*(0.56/(0.124*L))) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left volume rp.le) cost0

/-- A quarter of 10⁻³ in normalized rV units, on the whole ray. -/
theorem high_payment_1500 (T : Finset (ℕ×ℕ)) (S : (ℕ×ℕ) → ℝ)
    {h r V0 : ℝ} (height : 1500 ≤ h)
    (rad : 0.4851*(2:ℝ)^(h/2) ≤ r)
    (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (degree : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k∈T,(k.2:ℝ) ≤ 0.075*h)
    (marked : ∀ k∈T,2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h)
    (box_price : ∀ k∈T,S k ≤ 0.063 * (r/2 * highPrimeEta (h*log 2) * (D r k+V h r k))) :
    (∑ k∈T,S k) ≤ 0.00025*(r*V0) := by
  have h0 : 0 ≤ h := by linarith only [height]
  have lp : 0 < h*log 2 := mul_pos (by linarith only [height]) (log_pos (by norm_num))
  have Ccap : (1500:ℝ)*log 2 ≤ 1040 := by linarith only [log_two_lt_d9]
  have floorL : (1039:ℝ) ≤ h*log 2 := (height_log_at_1500 height).1
  have gcdLog (v : ℝ) (vCap : v ≤ 0.075*(h*log 2)) :=
    gcd_log_at_anchor (by norm_num) height Ccap
      (G:=9.3) (by norm_num) (by norm_num) vCap
  have paid := scalar_at_anchor (H:=1500) (C:=1040) (E:=0.0471) (G:=9.3) (R:=114)
    (by norm_num) height Ccap (eta_of_floor (by norm_num) floorL (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (exp_diag (d:=25) (by norm_num)) (exp_minor (d:=60) (by norm_num))
    (show _ ≤ 0.00025*(0.56/0.124) by norm_num)
  exact high_payment T S h0 lp (by positivity) (by norm_num) gcdLog paid rad volume degree short marked box_price

/-- The high-mark payment throughout the whole region where the score main term applies. -/
theorem high_payment_1442 (T : Finset (ℕ×ℕ)) (S : (ℕ×ℕ) → ℝ)
    {h r V0 : ℝ} (height : 1442 ≤ h) (Lmin : 1000 ≤ h*log 2)
    (rad : 0.4851*(2:ℝ)^(h/2) ≤ r)
    (volume : 0.56/(0.124*(h*log 2)) ≤ V0)
    (degree : ∀ k∈T,(k.1:ℝ)+k.2 ≤ 0.55*h)
    (short : ∀ k∈T,(k.2:ℝ) ≤ 0.075*h)
    (marked : ∀ k∈T,2*(k.1:ℝ)+k.2 ≤ 2*(14/29)*h)
    (box_price : ∀ k∈T,S k ≤ 0.063 * (r/2 * highPrimeEta (h*log 2) * (D r k+V h r k))) :
    (∑ k∈T,S k) ≤ 0.0005*(r*V0) := by
  have h0 : 0 ≤ h := by linarith only [height]
  have lp : 0 < h*log 2 := mul_pos (by linarith only [height]) (log_pos (by norm_num))
  have Ccap : (1442:ℝ)*log 2 ≤ 1000 := by linarith only [log_two_lt_d9]
  have floorL : (1000:ℝ) ≤ h*log 2 := Lmin
  have gcdLog (v : ℝ) (vCap : v ≤ 0.075*(h*log 2)) :=
    gcd_log_at_anchor (by norm_num) height Ccap
      (G:=9.12) (by norm_num) (by norm_num) vCap
  have paid := scalar_at_anchor (H:=1442) (C:=1000) (E:=0.048) (G:=9.12) (R:=110)
    (by norm_num) height Ccap (eta_of_floor (by norm_num) floorL (by norm_num) (by norm_num))
    (by norm_num) (by norm_num) (exp_diag (d:=24) (by norm_num)) (exp_minor (d:=58) (by norm_num))
    (show _ ≤ 0.0005*(0.56/0.124) by norm_num)
  exact high_payment T S h0 lp (by positivity) (by norm_num) gcdLog paid rad volume degree short marked box_price

#print axioms high_payment_1500
#print axioms high_payment_1442

end
end OppermannP2.MonotoneHighMarkScalar1500Audit
