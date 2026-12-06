import OppermannP2.Analytic.HeadTail.PrefixCrossedConstantsAudit
import OppermannP2.Analytic.HeadTail.HeadTailWindowSpatialAudit

/-! Rational and monotone scalar estimates for the head and shortest tail split. -/
namespace OppermannP2.HeadTailLowScalar

open Real PrefixCrossedConstantsAudit ScoreSieveDirectedTranscendentals

noncomputable section

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

abbrev h₀ : ℝ := 1000 / 0.69314719
abbrev dyad (x : ℝ) : ℝ := (2:ℝ)^x

private abbrev scale : ℕ := 10^25

private theorem exp_upper (x u : ℚ) (domain : |x/(2^7:ℚ)| ≤ 1)
    (bound : (expUpper x 7 20 scale : ℚ)/scale ≤ u) : exp (x:ℝ) ≤ (u:ℝ) := by
  have h := expUpper_sound x 7 20 scale (by decide +kernel) (by decide +kernel) domain
  have n : (((expUpper x 7 20 scale : ℚ)/scale:ℚ):ℝ) ≤ (u:ℝ) := Rat.cast_le.mpr bound
  push_cast at n
  simp only [scale,Nat.cast_pow,Nat.cast_ofNat] at h
  exact h.trans n

theorem height_of_log {h : ℝ} (floor : 1000 ≤ h*log 2) : h₀ ≤ h := by
  have hl : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hp : 0 ≤ h := nonneg_of_mul_nonneg_left (by linarith only [floor]) hl
  apply (div_le_iff₀ (by norm_num)).mpr
  exact floor.trans (mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9]) hp)

theorem log_upper {h : ℝ} (height : h₀ ≤ h) : h*log 2 ≤ 1000*(h/h₀) := by
  have hp : 0 ≤ h := (show 0 ≤ h₀ by norm_num).trans height
  calc
    h*log 2 ≤ h*0.69314719 := mul_le_mul_of_nonneg_left (by linarith only [log_two_lt_d9]) hp
    _ = _ := by unfold h₀; ring

/-- A single ray bound for all polynomial times exponential prices in the low-mark budget. -/
theorem anchored {h rate : ℝ} (height : h₀ ≤ h) (decay : rate ≤ -0.01)
    (degree : ℕ) (degreeLe : degree ≤ 6) :
    (h/h₀)^degree*dyad (rate*h) ≤ dyad (rate*h₀) := by
  have ll : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hp : 0 < h₀ := by norm_num
  have y0 : 0 ≤ h/h₀ := div_nonneg (hp.le.trans height) hp.le
  have ratio : h/h₀ ≤ exp ((h-h₀)/h₀) := by
    calc
      h/h₀=(h-h₀)/h₀+1 := by field_simp; ring
      _≤_ := add_one_le_exp _
  have power := pow_le_pow_left₀ y0 ratio degree
  rw [←exp_nat_mul] at power
  simp only [dyad, rpow_def_of_pos (show 0 < (2:ℝ) by norm_num)]
  refine (mul_le_mul_of_nonneg_right power (exp_pos _).le).trans ?_
  rw [←exp_add]
  apply exp_le_exp.mpr
  have d6 : (degree:ℝ) ≤ 6 := by exact_mod_cast degreeLe
  have logarithmic := mul_le_mul_of_nonneg_left decay ll.le
  have fast : (degree:ℝ)/h₀ + log (2:ℝ)*rate ≤ 0 := by
    norm_num only [h₀] at *
    linarith only [d6,logarithmic,log_two_gt_d9]
  have drop := mul_nonpos_of_nonpos_of_nonneg fast (sub_nonneg.mpr height)
  nlinarith only [drop]

/-- Transfer a polynomial envelope and an outward dyadic value at the anchor. -/
theorem monomial_price {h rate A c cap : ℝ} {k : ℕ} (height : h₀ ≤ h)
    (decay : rate ≤ -0.01) (degree : k ≤ 6) (c0 : 0 ≤ c)
    (amplitude : A ≤ c*(h/h₀)^k) (atAnchor : dyad (rate*h₀) ≤ cap) :
    A*dyad (rate*h) ≤ c*cap := by
  calc
    _ ≤ c*((h/h₀)^k*dyad (rate*h)) := by
      rw [←mul_assoc]
      exact mul_le_mul_of_nonneg_right amplitude (rpow_pos_of_pos (by norm_num) _).le
    _ ≤ c*dyad (rate*h₀) := mul_le_mul_of_nonneg_left (anchored height decay k degree) c0
    _ ≤ _ := mul_le_mul_of_nonneg_left atAnchor c0

private theorem log_fee_anchor : log (1104*1000+4:ℝ) ≤ 13.96875 := by
  have h := expLower_sound (13.96875:ℚ) 7 20 scale
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have n : (1104*1000+4:ℚ) ≤ ((expUpper (-13.96875) 7 20 scale : ℚ)/scale)⁻¹ := by decide +kernel
  have r : ((1104*1000+4:ℚ):ℝ) ≤ ((((expUpper (-13.96875) 7 20 scale : ℚ)/scale)⁻¹:ℚ):ℝ) :=
    Rat.cast_le.mpr n
  push_cast at r
  simp only [scale,Nat.cast_pow,Nat.cast_ofNat] at h
  have step := log_le_log (by positivity : (0:ℝ)<1104*1000+4) (r.trans h)
  rw [log_exp] at step
  exact_mod_cast step

theorem comparison_ray {h : ℝ} (height : h₀ ≤ h) :
    1.02+0.32*log (1104*(h*log 2)+4) ≤ 5.49*(h/h₀) := by
  let y := h/h₀
  have yp : 0<y := div_pos ((show 0<h₀ by norm_num).trans_le height) (by norm_num)
  have y1 : 1≤y := (one_le_div (by norm_num : 0<h₀)).mpr height
  have upper : 1104*(h*log 2)+4 ≤ (1104*1000+4)*y := by
    linarith only [log_upper height, y1, (show y=h/h₀ from rfl)]
  have positive : 0 < 1104*(h*log 2)+4 := by
    have hp := (show 0<h₀ by norm_num).trans_le height
    have lp := log_pos (by norm_num : 1<(2:ℝ))
    positivity
  have logarithmic := log_le_log positive upper
  rw [log_mul (by norm_num : (1104*1000+4:ℝ)≠0) yp.ne'] at logarithmic
  have growth := log_le_sub_one_of_pos yp
  change 1.02+0.32*log (1104*(h*log 2)+4) ≤ 5.49*y
  calc
    _ ≤ 1.02+0.32*(log (1104*1000+4)+log y) :=
      add_le_add (le_refl (1.02:ℝ)) (mul_le_mul_of_nonneg_left logarithmic (by norm_num))
    _ ≤ 1.02+0.32*(13.96875+(y-1)) :=
      add_le_add (le_refl (1.02:ℝ)) (mul_le_mul_of_nonneg_left (add_le_add log_fee_anchor growth) (by norm_num))
    _ = 5.49+0.32*(y-1) := by ring
    _ ≤ _ := by linarith only [y1]

private theorem dyad_bound {x : ℝ} (q cap : ℚ) (xLe : x ≤ (q:ℝ)) (nonpos : q ≤ 0)
    (domain : |(q*0.6931471803)/(2^7:ℚ)| ≤ 1)
    (bound : (expUpper (q*0.6931471803) 7 20 scale:ℚ)/scale ≤ cap) : dyad x ≤ (cap:ℝ) :=
  (rpow_le_rpow_of_exponent_le (by norm_num) xLe).trans (dyadic_negative_cap q cap nonpos domain bound)

private theorem integer_dyad_bound {x : ℝ} {n : ℕ} (xLe : x ≤ -(n:ℝ)) :
    dyad x ≤ 1/(2:ℝ)^n := by
  calc
    _ ≤ dyad (-(n:ℝ)) := rpow_le_rpow_of_exponent_le (by norm_num) xLe
    _ = _ := by unfold dyad; rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,one_div]

private theorem rpow_bound {x u : ℝ} {m n : ℕ} (x0 : 0 ≤ x) (u0 : 0 ≤ u)
    (n0 : n ≠ 0) (bound : x^m ≤ u^n) : x^((m:ℝ)/n) ≤ u := by
  apply le_of_pow_le_pow_left₀ n0 u0
  rw [←rpow_mul_natCast x0, div_mul_cancel₀ _ (by exact_mod_cast n0 : (n:ℝ) ≠ 0), rpow_natCast]
  exact bound

private theorem inverse_rpow_bound {x u : ℝ} {m n : ℕ} (x0 : 0 ≤ x) (u0 : 0 ≤ u)
    (n0 : n ≠ 0) (bound : (x⁻¹)^m ≤ u^n) : x^(-(m:ℝ)/n) ≤ u := by
  rw [neg_div, rpow_neg_eq_inv_rpow]
  exact rpow_bound (inv_nonneg.mpr x0) u0 n0 bound

private abbrev diagonalRate : ℝ := -0.02705
private abbrev tailPositiveRate : ℝ := -0.021925
private abbrev tailInverseRate : ℝ := -0.0234625
private abbrev headPositiveRate : ℝ := -0.038
private abbrev headInverseRate : ℝ := -0.0315
private abbrev longPositiveRate : ℝ := -0.15205
private abbrev longInverseRate : ℝ := -0.192625
private abbrev tinyRate : ℝ := -0.4877

private theorem diagonal_exp : dyad (diagonalRate*h₀) ≤ 0.000000000001789678 := by
  exact dyad_bound (-4995/128) 0.000000000001789678
    (x:=diagonalRate*h₀) (by norm_num [diagonalRate,h₀]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem tail_positive_exp : dyad (tailPositiveRate*h₀) ≤ 0.000000000301944 := by
  exact dyad_bound (-253/8) 0.000000000301944
    (x:=tailPositiveRate*h₀) (by norm_num [tailPositiveRate,h₀]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem tail_inverse_exp : dyad (tailInverseRate*h₀) ≤ 0.000000000064866 := by
  exact dyad_bound (-1083/32) 0.000000000064866
    (x:=tailInverseRate*h₀) (by norm_num [tailInverseRate,h₀]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem head_positive_exp : dyad (headPositiveRate*h₀) ≤ 0.000000000000000031438 := by
  exact dyad_bound (-7017/128) 0.000000000000000031438
    (x:=headPositiveRate*h₀) (by norm_num [headPositiveRate,h₀]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem head_inverse_exp : dyad (headInverseRate*h₀) ≤ 0.000000000000020987 := by
  exact dyad_bound (-727/16) 0.000000000000020987
    (x:=headInverseRate*h₀) (by norm_num [headInverseRate,h₀]) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

private theorem long_positive_exp : dyad (longPositiveRate*h₀) ≤ 1/(2:ℝ)^100 :=
  integer_dyad_bound (by norm_num [longPositiveRate,h₀])

private theorem long_inverse_exp : dyad (longInverseRate*h₀) ≤ 1/(2:ℝ)^100 :=
  integer_dyad_bound (by norm_num [longInverseRate,h₀])

private theorem tiny_exp : dyad (tinyRate*h₀) ≤ 1/(2:ℝ)^100 :=
  integer_dyad_bound (by norm_num [tinyRate,h₀])

open HeadTailWindowMoment

private abbrev Pbase : ℝ := 38.8495
private abbrev Ubase : ℝ := 36.0495
private abbrev linCap (a : ℝ) : ℝ := 2*0.69314719/a
private abbrev epsCap (a : ℝ) : ℝ := 0.0005/a+151.3/(4*a^4)+181.56/a^5+0.000000000000001

private theorem small_exp_window : exp (-(Ubase:ℝ)) ≤ 0.000000000000001 := by
  convert exp_upper (-36.0495) 0.000000000000001 (by decide +kernel) (by decide +kernel) using 1
  all_goals norm_num [Ubase]

private theorem window_lin_cap {a A : ℝ} (A0 : 0 < A) (cap : A ≤ a) : windowLin a ≤ linCap A := by
  unfold windowLin linCap
  exact (div_le_div_of_nonneg_right (by linarith only [log_two_lt_d9]) (A0.trans_le cap).le).trans
    (div_le_div_of_nonneg_left (by norm_num) A0 cap)

private theorem window_eps_cap {a A : ℝ} (A0 : Ubase ≤ A) (cap : A ≤ a) : windowEps a 0.0005 ≤ epsCap A := by
  have pos : 0 < A := (show 0<Ubase by norm_num).trans_le A0
  have d1 := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.0005) pos cap
  have d4 : (151.3:ℝ)/(4*a^4) ≤ 151.3/(4*A^4) := by
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le cap 4) (by norm_num)
  have d5 : (181.56:ℝ)/a^5 ≤ 181.56/A^5 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ pos.le cap 5)
  have e := (exp_le_exp.mpr (neg_le_neg (A0.trans cap))).trans small_exp_window
  exact add_le_add (add_le_add (add_le_add d1 d4) d5) e

private def windowPolynomial (q g lin eps gamma tail : ℝ) : ℝ :=
  gamma*(lin^2*(q*(1+q)*g^3)+2*lin*(lin+eps)*(q*g^2)+(lin+eps)^2*g)+tail*g

private theorem window_cap {h t sig A q g gamma tail : ℝ} (Amin : Ubase ≤ A)
    (a : A ≤ lowerEdge 0.1041 sig h 0.0005)
    (qc : dyad (-t) ≤ q) (gc : PrefixCrossedMomentsAudit.G t ≤ g)
    (ga : windowGamma 0.1041 sig h ≤ gamma) (ta : dyad (-t*(sig*h)) ≤ tail)
    (gt : 0<t) :
    windowMoment t 0.1041 sig h 0.0005 ≤ windowPolynomial q g (linCap A) (epsCap A) gamma tail := by
  have ap : 0 < lowerEdge 0.1041 sig h 0.0005 := (show 0<Ubase by norm_num).trans_le (Amin.trans a)
  have qp : 0 < dyad (-t) := rpow_pos_of_pos (by norm_num) _
  have q1 : dyad (-t) < 1 := by
    simpa using rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (neg_lt_zero.mpr gt)
  have g0 : 0 ≤ PrefixCrossedMomentsAudit.G t := by
    unfold PrefixCrossedMomentsAudit.G
    exact inv_nonneg.mpr (sub_nonneg.mpr q1.le)
  have hq : 0 ≤ q := qp.le.trans qc
  have gg : 0 ≤ g := g0.trans gc
  have l0 : 0 ≤ windowLin (lowerEdge 0.1041 sig h 0.0005) := by unfold windowLin; positivity
  have e0 : 0 ≤ windowEps (lowerEdge 0.1041 sig h 0.0005) 0.0005 := by unfold windowEps; positivity
  have gam0 : 0 ≤ windowGamma 0.1041 sig h := by
    unfold windowGamma PrefixCrossedMomentsAudit.dyad
    positivity
  have tail0 : 0 ≤ dyad (-t*(sig*h)) := (rpow_pos_of_pos (by norm_num) _).le
  have gamma0 : 0 ≤ gamma := gam0.trans ga
  have tc0 : 0 ≤ tail := tail0.trans ta
  have lp := window_lin_cap ((show 0<Ubase by norm_num).trans_le Amin) a
  have ep := window_eps_cap Amin a
  have eq : windowMoment t 0.1041 sig h 0.0005 =
      windowPolynomial (dyad (-t)) (PrefixCrossedMomentsAudit.G t)
        (windowLin (lowerEdge 0.1041 sig h 0.0005))
        (windowEps (lowerEdge 0.1041 sig h 0.0005) 0.0005) (windowGamma 0.1041 sig h) (dyad (-t*(sig*h))) := by
    unfold windowMoment windowPolynomial squareMoment first second zeroth PrefixCrossedMomentsAudit.G
    simp only [div_eq_mul_inv, ← inv_pow]
    rfl
  rw [eq]
  unfold windowPolynomial
  gcongr

private theorem P_edge {h : ℝ} (floor : 1000 ≤ h*log 2) : Pbase ≤ lowerEdge 0.1041 0.0132 h 0.0005 := by
  unfold lowerEdge Pbase
  linarith only [floor]

private theorem U_edge {h : ℝ} (floor : 1000 ≤ h*log 2) : Ubase ≤ lowerEdge 0.1041 0.016 h 0.0005 := by
  unfold lowerEdge Ubase
  linarith only [floor]

private theorem P_gamma {h : ℝ} (height : h₀ ≤ h) : windowGamma 0.1041 0.0132 h ≤ (1+0.00000392)/2 := by
  have e := dyad_bound (-2299/128) 0.00000392 (x:=(-0.01245)*h₀) (by norm_num [h₀])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h' := mul_le_mul_of_nonpos_left height (show (-0.01245:ℝ)≤0 by norm_num)
  have d := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h').trans e
  have paid := div_le_div_of_nonneg_right (add_le_add (le_refl (1:ℝ)) d) (by norm_num : (0:ℝ)≤2)
  simpa [windowGamma,PrefixCrossedMomentsAudit.dyad,
    show (3*0.0132-0.1041/2:ℝ)= -0.01245 by norm_num] using paid

private theorem U_gamma {h : ℝ} (height : h₀ ≤ h) : windowGamma 0.1041 0.016 h ≤ (1+0.017507)/2 := by
  have e := dyad_bound (-747/128) 0.017507 (x:=(-0.00405)*h₀) (by norm_num [h₀])
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have h' := mul_le_mul_of_nonpos_left height (show (-0.00405:ℝ)≤0 by norm_num)
  have d := (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) h').trans e
  have paid := div_le_div_of_nonneg_right (add_le_add (le_refl (1:ℝ)) d) (by norm_num : (0:ℝ)≤2)
  simpa [windowGamma,PrefixCrossedMomentsAudit.dyad,
    show (3*0.016-0.1041/2:ℝ)= -0.00405 by norm_num] using paid

theorem window_positive_cap {h : ℝ} (floor : 1000 ≤ h*log 2) : windowMoment (1/2) 0.1041 0.0132 h 0.0005 ≤ 0.04794 := by
  have tail : dyad (-(1/2)*(0.0132*h)) ≤ 0.00136620 := by
    have h' := mul_le_mul_of_nonpos_left (height_of_log floor) (show (-0.0066:ℝ)≤0 by norm_num)
    have eq : -(1/2:ℝ)*(0.0132*h) = -0.0066*h := by ring
    rw [eq]
    exact (rpow_le_rpow_of_exponent_le (by norm_num) h').trans (dyad_bound (-609/64) 0.00136620
      (by norm_num [h₀]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have q : dyad (-(1/2)) ≤ 0.70710679 := by
    convert dyadic_negative_cap (-1/2) 0.70710679 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) using 1
    all_goals norm_num [dyad]
  have g : PrefixCrossedMomentsAudit.G (1/2) ≤ 3.41422 := by
    convert geometric_half using 1
    all_goals simp [PrefixCrossedMomentsAudit.G,PrefixCrossedMomentsAudit.dyad,neg_div]
  exact (window_cap (by norm_num : Ubase≤Pbase) (P_edge floor) q g
    (P_gamma (height_of_log floor)) tail (by norm_num)).trans
      (by norm_num [windowPolynomial,linCap,epsCap,Pbase])

theorem window_inverse_cap {h : ℝ} (floor : 1000 ≤ h*log 2) : windowMoment (1/4) 0.1041 0.016 h 0.0005 ≤ 0.45949 := by
  have tail : dyad (-(1/4)*(0.016*h)) ≤ 0.0183813 := by
    have h' := mul_le_mul_of_nonpos_left (height_of_log floor) (show (-0.004:ℝ)≤0 by norm_num)
    have eq : -(1/4:ℝ)*(0.016*h) = -0.004*h := by ring
    rw [eq]
    exact (rpow_le_rpow_of_exponent_le (by norm_num) h').trans (dyad_bound (-369/64) 0.0183813
      (by norm_num [h₀]) (by decide +kernel) (by decide +kernel) (by decide +kernel))
  have q : dyad (-(1/4)) ≤ 0.84089642 := by
    convert dyadic_negative_cap (-1/4) 0.84089642 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) using 1
    all_goals norm_num [dyad]
  have g : PrefixCrossedMomentsAudit.G (1/4) ≤ 6.2853 := by
    convert geometric_quarter using 1
    all_goals simp [PrefixCrossedMomentsAudit.G,PrefixCrossedMomentsAudit.dyad,neg_div]
  exact (window_cap le_rfl (U_edge floor) q g
    (U_gamma (height_of_log floor)) tail (by norm_num)).trans
      (by norm_num [windowPolynomial,linCap,epsCap,Ubase])

/-- All low-mark scalar terms grouped by their binary decay rate. The
common sixth power covers the growing polynomial factors on the full ray. -/
def rayEnvelope (h : ℝ) : ℝ :=
  (h/h₀)^6 * (7587174480*dyad (diagonalRate*h) + 21254161*dyad (tailPositiveRate*h) +
    64394408*dyad (tailInverseRate*h) + 14332648*dyad (headPositiveRate*h) +
    9462546*dyad (headInverseRate*h) + 141713281960*
      max (dyad (longPositiveRate*h)) (max (dyad (longInverseRate*h)) (dyad (tinyRate*h))))

theorem ray_envelope_bound {h : ℝ} (height : h₀ ≤ h) : rayEnvelope h < 0.02418 := by
  let y := h/h₀
  have d := (anchored height (rate:=diagonalRate) (by norm_num) 6 le_rfl).trans diagonal_exp
  have p := (anchored height (rate:=tailPositiveRate) (by norm_num) 6 le_rfl).trans tail_positive_exp
  have u := (anchored height (rate:=tailInverseRate) (by norm_num) 6 le_rfl).trans tail_inverse_exp
  have hp := (anchored height (rate:=headPositiveRate) (by norm_num) 6 le_rfl).trans head_positive_exp
  have hu := (anchored height (rate:=headInverseRate) (by norm_num) 6 le_rfl).trans head_inverse_exp
  have lp := (anchored height (rate:=longPositiveRate) (by norm_num) 6 le_rfl).trans long_positive_exp
  have lu := (anchored height (rate:=longInverseRate) (by norm_num) 6 le_rfl).trans long_inverse_exp
  have tiny := (anchored height (rate:=tinyRate) (by norm_num) 6 le_rfl).trans tiny_exp
  have minor : y^6 * max (dyad (longPositiveRate*h))
      (max (dyad (longInverseRate*h)) (dyad (tinyRate*h))) ≤ 1/(2:ℝ)^100 := by
    rw [mul_max_of_nonneg _ _ (by positivity),mul_max_of_nonneg _ _ (by positivity)]
    exact max_le lp (max_le lu tiny)
  unfold rayEnvelope
  simp only [mul_add]
  simp only [mul_left_comm ((h/h₀)^6)]
  have bound := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left d (by norm_num : (0:ℝ)≤7587174480))
    (mul_le_mul_of_nonneg_left p (by norm_num : (0:ℝ)≤21254161)))
    (mul_le_mul_of_nonneg_left u (by norm_num : (0:ℝ)≤64394408)))
    (mul_le_mul_of_nonneg_left hp (by norm_num : (0:ℝ)≤14332648)))
    (mul_le_mul_of_nonneg_left hu (by norm_num : (0:ℝ)≤9462546)))
    (mul_le_mul_of_nonneg_left minor (by norm_num : (0:ℝ)≤141713281960))
  exact bound.trans_lt (by norm_num)

/-- Convert the combined low-mark and high-mark costs to the count theorem's units. -/
theorem add_high_mark {h r V low high : ℝ} (floor : 1000 ≤ h*log 2) (rad : 0 ≤ r)
    (density : 0.56/(0.124*(h*log 2)) ≤ V)
    (lowPayment : low ≤ r/(h*log 2)*rayEnvelope h) (highPayment : high ≤ 0.0005*(r*V)) :
    low+high ≤ 0.005855*(r*V) := by
  have logPositive : 0 < h*log 2 := by linarith only [floor]
  have V0 : 0 ≤ V := (by positivity : 0 ≤ (0.56:ℝ)/(0.124*(h*log 2))).trans density
  have conversion : r/(h*log 2) ≤ (0.124/0.56)*(r*V) := by
    have bound := mul_le_mul_of_nonneg_left density (show (0:ℝ) ≤ 0.124/0.56*r by positivity)
    rw [show (0.124/0.56*r)*(0.56/(0.124*(h*log (2:ℝ))))=r/(h*log 2) by ring] at bound
    exact bound.trans_eq (by ring)
  have low := (lowPayment.trans (mul_le_mul_of_nonneg_left
    (ray_envelope_bound (height_of_log floor)).le (by positivity))).trans
      (mul_le_mul_of_nonneg_right conversion (by norm_num : (0:ℝ) ≤ 0.02418))
  have paid := add_le_add low highPayment
  have budget := mul_le_mul_of_nonneg_right (by norm_num : (0.124/0.56:ℝ)*0.02418+0.0005 ≤ 0.005855)
    (mul_nonneg rad V0)
  nlinarith only [paid,budget]

private structure Growth (y x c : ℝ) (n : ℕ) : Prop where
  nonneg : 0 ≤ x
  bound : x ≤ c*y^n

private theorem Growth.mul {y x z c d : ℝ} {m n : ℕ} (xy : Growth y x c m) (zy : Growth y z d n) :
    Growth y (x*z) (c*d) (m+n) := by
  refine ⟨mul_nonneg xy.nonneg zy.nonneg, ?_⟩
  exact (mul_le_mul xy.bound zy.bound zy.nonneg (xy.nonneg.trans xy.bound)).trans_eq (by rw [pow_add]; ring)

private theorem Growth.scale {y x c s : ℝ} {m : ℕ} (xy : Growth y x c m) (s0 : 0 ≤ s) :
    Growth y (s*x) (s*c) m :=
  ⟨mul_nonneg s0 xy.nonneg, (mul_le_mul_of_nonneg_left xy.bound s0).trans_eq (by ring)⟩

private theorem Growth.add {y x z c d : ℝ} {m : ℕ} (xy : Growth y x c m) (zy : Growth y z d m) :
    Growth y (x+z) (c+d) m :=
  ⟨add_nonneg xy.nonneg zy.nonneg, (add_le_add xy.bound zy.bound).trans_eq (by ring)⟩

private theorem Growth.extend {y x c : ℝ} {m n : ℕ} (xy : Growth y x c m) (hy : 1 ≤ y) (le : m ≤ n) :
    Growth y x c n := by
  have hp : 0 < y := zero_lt_one.trans_le hy
  have c0 : 0 ≤ c := nonneg_of_mul_nonneg_left (xy.nonneg.trans xy.bound) (pow_pos hp _)
  exact ⟨xy.nonneg, xy.bound.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hy le) c0)⟩

private theorem Growth.cap {y x c d : ℝ} {m : ℕ} (xy : Growth y x c m) (hy : 0 ≤ y) (cd : c ≤ d) :
    Growth y x d m :=
  ⟨xy.nonneg, xy.bound.trans (mul_le_mul_of_nonneg_right cd (pow_nonneg hy _))⟩

private theorem Growth.constant {y x c : ℝ} (x0 : 0 ≤ x) (xc : x ≤ c) : Growth y x c 0 :=
  ⟨x0, by simpa using xc⟩

private abbrev tailFee (J : ℝ) := 1.644*((J*(2*J+1))*(2*J+1))
private abbrev foldFee (J : ℝ) := 3.288*(J*(2*J+1))
private abbrev headFee (J : ℝ) := 1.162075*(2*J+1)

private abbrev diagonalCoeff (J A s d f : ℝ) :=
  let core := 3.41422*(A*s)
  (tailFee J*(core*d)+headFee J*(core*d)) +
    (foldFee J*((3.464102*0.032)*(core*f))+
      (1.162075*(3.464102*0.032))*(core*f)) +
    (2*0.896*2.829*3.41422)*A

private abbrev positiveCoeff (J B P E : ℝ) :=
  tailFee J*(3.41422*(B*P)) +
    foldFee J*((3.41422*10.392306)*(B*((3*0.032)*P+(3*3.41422)*E)))

private abbrev inverseCoeff (J C U E : ℝ) :=
  tailFee J*(1.72548*(C*U)) +
    foldFee J*((1.72548*41.03246)*(C*((3*0.000026)*U+(2*6.2853)*E)))

private abbrev headPositiveCoeff (J B : ℝ) :=
  headFee J*((3.41422^2)*B)+(1.162075*10.392306*0.032*3.41422^2)*B

private abbrev headInverseCoeff (J C : ℝ) :=
  headFee J*((1.72548*6.2853)*C)+(1.162075*41.03246*0.000026*1.72548*6.2853)*C

/-- The low-mark scalar formula in units of `r/log X`. `A B C` are the
three Fourier coefficients. `s d f` are the diagonal moment and widths,
`P U` the short-axis moments, and `EP EU` the large-fold tails. -/
def lowScalar (h J A B C s d f P U EP EU : ℝ) : ℝ :=
  diagonalCoeff J A s d f*dyad (diagonalRate*h) + positiveCoeff J B P EP*dyad (tailPositiveRate*h) +
    inverseCoeff J C U EU*dyad (tailInverseRate*h) + headPositiveCoeff J B*dyad (headPositiveRate*h) +
    headInverseCoeff J C*dyad (headInverseRate*h) +
    (((2*0.896*3.41422)*B)*dyad (longPositiveRate*h) +
      ((2*0.896*1.72548)*C)*dyad (longInverseRate*h) +
      (16*((h+1)^2*(h*log 2))/(0.4851:ℝ)^2)*dyad (tinyRate*h))

/-- A common root and eight decay rates replace any height subdivision. -/
theorem low_scalar_to_envelope {h J A B C s d f P U EP EU : ℝ} (height : h₀ ≤ h)
    (Jc : Growth (h/h₀) J 5.49 1)
    (Ac : Growth (h/h₀) A 2250.57 1) (Bc : Growth (h/h₀) B 85933.22 1) (Cc : Growth (h/h₀) C 62667.50 1)
    (sc : Growth (h/h₀) s 9.477 1) (dc : Growth (h/h₀) d 78.0817 1) (fc : Growth (h/h₀) f 81.2817 1)
    (P0 : 0 ≤ P) (Pc : P ≤ 0.04794) (U0 : 0 ≤ U) (Uc : U ≤ 0.45949)
    (EP0 : 0 ≤ EP) (EPc : EP ≤ 0.000000003664) (EU0 : 0 ≤ EU) (EUc : EU ≤ 0.00000000000000000002704) :
    lowScalar h J A B C s d f P U EP EU ≤ rayEnvelope h := by
  let y := h/h₀
  have y1 : 1≤y := (one_le_div (by norm_num : 0<h₀)).mpr height
  have y0 : 0≤y := zero_le_one.trans y1
  have F : Growth y (2*J+1) 11.98 1 := by
    have j := Jc.bound
    refine ⟨by positivity [Jc.nonneg], ?_⟩
    rw [pow_one] at j ⊢
    change J≤5.49*y at j
    linarith only [j,y1]
  have ft : Growth y (tailFee J) (1.644*((5.49*11.98)*11.98)) 3 :=
    ((Jc.mul F).mul F).scale (by norm_num)
  have ff : Growth y (foldFee J) (3.288*(5.49*11.98)) 2 := (Jc.mul F).scale (by norm_num)
  have fh : Growth y (headFee J) (1.162075*11.98) 1 := F.scale (by norm_num)
  have D := (((Ac.mul sc).scale (show (0:ℝ)≤3.41422 by norm_num)).mul dc)
  have FD := (((Ac.mul sc).scale (show (0:ℝ)≤3.41422 by norm_num)).mul fc)
  have dp := ft.mul D
  have dh := (fh.mul D).extend y1 (by decide : 1+((1+1)+1)≤6)
  have df := (ff.mul (FD.scale (show (0:ℝ)≤3.464102*0.032 by norm_num))).extend y1
    (by decide : (1+1)+((1+1)+1)≤6)
  have dfh := (FD.scale (show (0:ℝ)≤1.162075*(3.464102*0.032) by norm_num)).extend y1
    (by decide : (1+1)+1≤6)
  have dl := (Ac.scale (show (0:ℝ)≤2*0.896*2.829*3.41422 by norm_num)).extend y1 (by decide : 1≤6)
  have diagonals : Growth y (diagonalCoeff J A s d f) 7587174480 6 :=
    (((dp.add dh).add (df.add dfh)).add dl).cap y0 (by norm_num)
  have wp : Growth y P 0.04794 0 := Growth.constant P0 Pc
  have wu : Growth y U 0.45949 0 := Growth.constant U0 Uc
  have ep : Growth y EP 0.000000003664 0 := Growth.constant EP0 EPc
  have eu : Growth y EU 0.00000000000000000002704 0 := Growth.constant EU0 EUc
  have p0 := (ft.mul ((Bc.mul wp).scale (show (0:ℝ)≤3.41422 by norm_num))).extend y1 (by decide : 3+(1+0)≤6)
  have p1 := (ff.mul ((Bc.mul ((wp.scale (show (0:ℝ)≤3*0.032 by norm_num)).add
      (ep.scale (show (0:ℝ)≤3*3.41422 by norm_num)))).scale (show (0:ℝ)≤3.41422*10.392306 by norm_num)))
        |>.extend y1 (by decide : 2+(1+0)≤6)
  have positive : Growth y (positiveCoeff J B P EP) 21254161 6 := (p0.add p1).cap y0 (by norm_num)
  have u0 := (ft.mul ((Cc.mul wu).scale (show (0:ℝ)≤1.72548 by norm_num))).extend y1 (by decide : 3+(1+0)≤6)
  have u1 := (ff.mul ((Cc.mul ((wu.scale (show (0:ℝ)≤3*0.000026 by norm_num)).add
      (eu.scale (show (0:ℝ)≤2*6.2853 by norm_num)))).scale (show (0:ℝ)≤1.72548*41.03246 by norm_num)))
        |>.extend y1 (by decide : 2+(1+0)≤6)
  have inverse : Growth y (inverseCoeff J C U EU) 64394408 6 := (u0.add u1).cap y0 (by norm_num)
  have bp := (fh.mul (Bc.scale (show (0:ℝ)≤3.41422^2 by norm_num))).extend y1 (by decide : 1+1≤6)
  have bpy := (Bc.scale (show (0:ℝ)≤1.162075*10.392306*0.032*3.41422^2 by norm_num)).extend y1 (by decide : 1≤6)
  have headP : Growth y (headPositiveCoeff J B) 14332648 6 := (bp.add bpy).cap y0 (by norm_num)
  have bu := (fh.mul (Cc.scale (show (0:ℝ)≤1.72548*6.2853 by norm_num))).extend y1 (by decide : 1+1≤6)
  have buy := (Cc.scale (show (0:ℝ)≤1.162075*41.03246*0.000026*1.72548*6.2853 by norm_num)).extend y1 (by decide : 1≤6)
  have headU : Growth y (headInverseCoeff J C) 9462546 6 := (bu.add buy).cap y0 (by norm_num)
  have lP := (Bc.scale (show (0:ℝ)≤2*0.896*3.41422 by norm_num)).extend y1 (by decide : 1≤6)
  have lU := (Cc.scale (show (0:ℝ)≤2*0.896*1.72548 by norm_num)).extend y1 (by decide : 1≤6)
  have h0 : 0≤h := (show 0≤h₀ by norm_num).trans height
  have heq : h=h₀*y := by dsimp [y]; field_simp
  have L : Growth y (h*log 2) 1000 1 :=
    ⟨mul_nonneg h0 (log_nonneg (by norm_num)), by simpa only [pow_one] using log_upper height⟩
  have hplus : Growth y (h+1) (h₀+1) 1 := by
    refine ⟨by positivity, ?_⟩
    rw [pow_one]
    nlinarith only [heq, y1]
  have Sq : Growth y ((h+1)^2) ((h₀+1)*(h₀+1)) (1+1) := by
    simpa only [pow_two] using hplus.mul hplus
  have tiny := (((Sq.mul L).scale (show (0:ℝ)≤16/(0.4851:ℝ)^2 by norm_num)).extend y1 (by decide : (1+1)+1≤6))
  have tiny₁ := tiny.bound
  have tiny₂ := tiny.nonneg
  rw [show (16/(0.4851:ℝ)^2)*((h+1)^2*(h*log 2)) = 16*((h+1)^2*(h*log 2))/(0.4851:ℝ)^2 by ring] at tiny₁ tiny₂
  let q := max (dyad (longPositiveRate*h)) (max (dyad (longInverseRate*h)) (dyad (tinyRate*h)))
  have subterms : (2*0.896*3.41422)*B + (2*0.896*1.72548)*C +
      16*((h+1)^2*(h*log 2))/(0.4851:ℝ)^2 ≤ 141713281960*y^6 := by
    have subtotal := add_le_add (add_le_add lP.bound lU.bound) tiny₁
    refine subtotal.trans ?_
    rw [←add_mul, ←add_mul]
    exact mul_le_mul_of_nonneg_right (by norm_num [h₀]) (by positivity)
  have minor : ((2*0.896*3.41422)*B)*dyad (longPositiveRate*h)+
      ((2*0.896*1.72548)*C)*dyad (longInverseRate*h)+
      (16*((h+1)^2*(h*log 2))/(0.4851:ℝ)^2)*dyad (tinyRate*h) ≤ 141713281960*y^6*q := by
    have pLe : dyad (longPositiveRate*h) ≤ q := le_max_left _ _
    have uLe : dyad (longInverseRate*h) ≤ q := (le_max_left _ (dyad (tinyRate*h))).trans (le_max_right _ _)
    have tLe : dyad (tinyRate*h) ≤ q := (le_max_right (dyad (longInverseRate*h)) _).trans (le_max_right _ _)
    have p := mul_le_mul_of_nonneg_left pLe lP.nonneg
    have u := mul_le_mul_of_nonneg_left uLe lU.nonneg
    have t := mul_le_mul_of_nonneg_left tLe tiny₂
    exact ((add_le_add (add_le_add p u) t).trans_eq (by simp only [q,add_mul])).trans
      (mul_le_mul_of_nonneg_right subterms (by unfold q dyad; positivity))
  have mulDyad {x c rate : ℝ} (g : Growth y x c 6) : x*dyad (rate*h) ≤ c*y^6*dyad (rate*h) :=
    mul_le_mul_of_nonneg_right g.bound (rpow_pos_of_pos (by norm_num) _).le
  have paid := add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (mulDyad (rate:=diagonalRate) diagonals) (mulDyad (rate:=tailPositiveRate) positive))
    (mulDyad (rate:=tailInverseRate) inverse)) (mulDyad (rate:=headPositiveRate) headP))
    (mulDyad (rate:=headInverseRate) headU)) minor
  exact paid.trans_eq (by unfold rayEnvelope; dsimp only [q,y]; ring)

private abbrev lambda : ℝ := 0.4851

def diagonalMultiplier (h : ℝ) : ℝ := (1567.5*(h*log 2/1000))*lambda^(-1/2:ℝ)

def positiveMultiplier (h : ℝ) : ℝ := (24.6*(h*log 2))*sqrt 2*lambda^(-5/4:ℝ)

def inverseMultiplier (h : ℝ) : ℝ := (30.4/lambda)*(h*log 2)

def diagonalRoot (h : ℝ) : ℝ := sqrt (8+(0.0791*h+0.5+3.41422)*log 2)

def diagonalWidth (h : ℝ) : ℝ := 0.05*h+3.4+1+1.54693

def foldedWidth (h : ℝ) : ℝ := 0.05*h+6.6+1+1.54693

def positiveFoldTail (h : ℝ) : ℝ := exp (-(lowerEdge 0.1041 0.0132 h 0.0005)/2)

def inverseFoldTail (h : ℝ) : ℝ := exp (-(5/4:ℝ)*(lowerEdge 0.1041 0.016 h 0.0005))

/-- Low-mark scalar price before multiplication by `r/log X`. -/
def scalarPrice (h J : ℝ) : ℝ :=
  lowScalar h J (diagonalMultiplier h) (positiveMultiplier h) (inverseMultiplier h)
    (diagonalRoot h) (diagonalWidth h) (foldedWidth h)
    (windowMoment (1/2) 0.1041 0.0132 h 0.0005) (windowMoment (1/4) 0.1041 0.016 h 0.0005)
    (positiveFoldTail h) (inverseFoldTail h)

private theorem alpha₀ : lambda^(-1/2:ℝ) ≤ 1.43577 := by
  simpa using inverse_rpow_bound (x:=lambda) (u:=1.43577) (m:=1) (n:=2)
    (by norm_num) (by norm_num) (by decide) (by norm_num [lambda])

private theorem alpha₁ : lambda^(-5/4:ℝ) ≤ 2.4700795 := by
  simpa using inverse_rpow_bound (x:=lambda) (u:=2.4700795) (m:=5) (n:=4)
    (by norm_num) (by norm_num) (by decide) (by norm_num [lambda])

private theorem fold_positive_cap {h : ℝ} (floor : 1000 ≤ h*log 2) : positiveFoldTail h ≤ 0.000000003664 := by
  have expCap : exp (-19.42475:ℝ) ≤ 0.000000003664 := by
    convert exp_upper (-19.42475) 0.000000003664 (by decide +kernel) (by decide +kernel) using 1
    all_goals norm_num
  have a := P_edge floor
  unfold Pbase at a
  exact (exp_le_exp.mpr (by linarith only [a])).trans expCap

private theorem fold_inverse_cap {h : ℝ} (floor : 1000 ≤ h*log 2) : inverseFoldTail h ≤ 0.00000000000000000002704 := by
  have expCap : exp (-45.061875:ℝ) ≤ 0.00000000000000000002704 := by
    convert exp_upper (-45.061875) 0.00000000000000000002704 (by decide +kernel) (by decide +kernel) using 1
    all_goals norm_num
  have a := U_edge floor
  unfold Ubase at a
  exact (exp_le_exp.mpr (by linarith only [a])).trans expCap

private theorem window_nonneg {t sig h : ℝ} (tp : 0<t) (a0 : 0 < lowerEdge 0.1041 sig h 0.0005) :
    0 ≤ windowMoment t 0.1041 sig h 0.0005 := by
  have q1 : PrefixCrossedMomentsAudit.dyad (-t) < 1 := by
    simpa [PrefixCrossedMomentsAudit.dyad] using rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ)<2) (neg_lt_zero.mpr tp)
  have den : 0 < 1-PrefixCrossedMomentsAudit.dyad (-t) := sub_pos.mpr q1
  unfold windowMoment windowGamma squareMoment first second zeroth windowLin windowEps PrefixCrossedMomentsAudit.G
  unfold PrefixCrossedMomentsAudit.dyad at den ⊢
  dsimp only
  positivity [Real.log_nonneg (by norm_num : (1:ℝ)≤2)]

/-- The directed numerical cap uses only `L ≥ 1000` and the actual rank fee. -/
theorem scalar_price_le_envelope {h J : ℝ} (floor : 1000 ≤ h*log 2) (J0 : 0 ≤ J)
    (Jc : J ≤ 1.02+0.32*log (1104*(h*log 2)+4)) : scalarPrice h J ≤ rayEnvelope h := by
  have height := height_of_log floor
  let y := h/h₀
  have y1 : 1≤y := (one_le_div (by norm_num : 0<h₀)).mpr height
  have y0 : 0≤y := zero_le_one.trans y1
  have h0 : 0≤h := (show 0≤h₀ by norm_num).trans height
  have heq : h=h₀*y := by dsimp [y]; field_simp
  have L : Growth y (h*log 2) 1000 1 :=
    ⟨mul_nonneg h0 (log_nonneg (by norm_num)), by simpa only [pow_one] using log_upper height⟩
  have Jg : Growth y J 5.49 1 := ⟨J0, by simpa only [pow_one] using Jc.trans (comparison_ray height)⟩
  have A : Growth y (diagonalMultiplier h) 2250.57 1 := by
    have lambdaNN := rpow_nonneg (by norm_num : 0≤lambda) (-1/2:ℝ)
    have g : Growth y (lambda^(-1/2:ℝ)) 1.43577 0 := Growth.constant lambdaNN alpha₀
    have p := ((L.scale (show (0:ℝ)≤1567.5/1000 by norm_num)).mul g).cap y0 (by norm_num : 1567.5/1000*1000*1.43577≤(2250.57:ℝ))
    convert p using 1
    unfold diagonalMultiplier
    ring
  have B : Growth y (positiveMultiplier h) 85933.22 1 := by
    have lambdaNN := rpow_nonneg (by norm_num : 0≤lambda) (-5/4:ℝ)
    have g : Growth y (lambda^(-5/4:ℝ)) 2.4700795 0 := Growth.constant lambdaNN alpha₁
    have sq : Growth y (sqrt 2) 1.41421357 0 :=
      Growth.constant (sqrt_nonneg _) (sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
    exact (((L.scale (show (0:ℝ)≤24.6 by norm_num)).mul sq).mul g).cap y0 (by norm_num)
  have C : Growth y (inverseMultiplier h) 62667.50 1 :=
    (L.scale (show (0:ℝ)≤30.4/lambda by norm_num)).cap y0 (by norm_num [lambda])
  have S : Growth y (diagonalRoot h) 9.477 1 := by
    refine ⟨sqrt_nonneg _, ?_⟩
    rw [pow_one,diagonalRoot]
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    have k : 0.0791*h+0.5+3.41422 ≤ (0.0791*h₀+0.5+3.41422)*y := by
      rw [heq]
      calc
        _ = 0.0791*h₀*y+(0.5+3.41422) := by ring
        _ ≤ 0.0791*h₀*y+(0.5+3.41422)*y :=
          add_le_add (le_refl _) (le_mul_of_one_le_right (by norm_num) y1)
        _ = _ := by ring
    have fg : 0 ≤ 0.0791*h+0.5+3.41422 := by positivity
    have lg : log (2:ℝ) ≤ 0.69314719 := log_two_lt_d9.le.trans (by norm_num)
    have v := mul_le_mul k lg (log_nonneg (by norm_num)) (fg.trans k)
    have fc : (8+(0.0791*h₀+0.5+3.41422)*0.69314719:ℝ) ≤ 9.477^2 := by norm_num [h₀]
    have pay := mul_le_mul_of_nonneg_right fc y0
    have yy : y≤y^2 := by simpa only [pow_one] using pow_le_pow_right₀ y1 (show 1≤ (2:ℕ) by decide)
    calc
      _ ≤ 8+((0.0791*h₀+0.5+3.41422)*y)*0.69314719 := add_le_add (le_refl _) v
      _ ≤ 8*y+((0.0791*h₀+0.5+3.41422)*y)*0.69314719 :=
        add_le_add (le_mul_of_one_le_right (by norm_num) y1) (le_refl _)
      _ = (8+(0.0791*h₀+0.5+3.41422)*0.69314719)*y := by ring
      _ ≤ 9.477^2*y := pay
      _ ≤ 9.477^2*y^2 := mul_le_mul_of_nonneg_left yy (by norm_num)
      _ = (9.477*y)^2 := by ring
  have D : Growth y (diagonalWidth h) 78.0817 1 := by
    unfold diagonalWidth
    refine ⟨by positivity, ?_⟩
    rw [pow_one,heq]
    have q := mul_le_mul_of_nonneg_right (show (0.05*h₀+3.4+1+1.54693:ℝ)≤78.0817 by norm_num [h₀]) y0
    calc
      _ = 0.05*(h₀*y)+(3.4+1+1.54693) := by ring
      _ ≤ 0.05*(h₀*y)+(3.4+1+1.54693)*y :=
        add_le_add (le_refl _) (le_mul_of_one_le_right (by norm_num) y1)
      _ = (0.05*h₀+3.4+1+1.54693)*y := by ring
      _ ≤ _ := q
  have F : Growth y (foldedWidth h) 81.2817 1 := by
    unfold foldedWidth
    refine ⟨by positivity, ?_⟩
    rw [pow_one,heq]
    have q := mul_le_mul_of_nonneg_right (show (0.05*h₀+6.6+1+1.54693:ℝ)≤81.2817 by norm_num [h₀]) y0
    calc
      _ = 0.05*(h₀*y)+(6.6+1+1.54693) := by ring
      _ ≤ 0.05*(h₀*y)+(6.6+1+1.54693)*y :=
        add_le_add (le_refl _) (le_mul_of_one_le_right (by norm_num) y1)
      _ = (0.05*h₀+6.6+1+1.54693)*y := by ring
      _ ≤ _ := q
  have P0 := window_nonneg (by norm_num : (0:ℝ)<1/2) ((show 0<Pbase by norm_num).trans_le (P_edge floor))
  have U0 := window_nonneg (by norm_num : (0:ℝ)<1/4) ((show 0<Ubase by norm_num).trans_le (U_edge floor))
  exact low_scalar_to_envelope height Jg A B C S D F P0 (window_positive_cap floor) U0 (window_inverse_cap floor)
    (exp_pos _).le (fold_positive_cap floor) (exp_pos _).le (fold_inverse_cap floor)

theorem scalar_price_plus_high {h J r V low high : ℝ} (floor : 1000 ≤ h*log 2) (J0 : 0 ≤ J)
    (Jc : J ≤ 1.02+0.32*log (1104*(h*log 2)+4)) (rad : 0 ≤ r)
    (density : 0.56/(0.124*(h*log 2)) ≤ V)
    (lowPayment : low ≤ r/(h*log 2)*scalarPrice h J) (highPayment : high ≤ 0.0005*(r*V)) :
    low+high ≤ 0.005855*(r*V) := by
  have L0 : 0 < h*log 2 := by linarith only [floor]
  exact add_high_mark floor rad density
    (lowPayment.trans (mul_le_mul_of_nonneg_left (scalar_price_le_envelope floor J0 Jc) (by positivity))) highPayment

theorem scalar_price_bound {h J : ℝ} (floor : 1000 ≤ h*log 2) (J0 : 0 ≤ J)
    (Jc : J ≤ 1.02+0.32*log (1104*(h*log 2)+4)) : scalarPrice h J < 0.02418 :=
  (scalar_price_le_envelope floor J0 Jc).trans_lt (ray_envelope_bound (height_of_log floor))

theorem head_group_cap : sqrt ((0.896:ℝ)^2+0.74^2) ≤ 1.162075 :=
  sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩

theorem folded_quotient_caps :
    2*(3:ℝ)^(1/2:ℝ) ≤ 3.464102 ∧ 2*(3:ℝ)^(3/2:ℝ) ≤ 10.392306 ∧
      2*(3:ℝ)^(11/4:ℝ) ≤ 41.03246 := by
  have first : (3:ℝ)^(1/2:ℝ) ≤ 1.732051 := by
    simpa using rpow_bound (x:=3) (u:=1.732051) (m:=1) (n:=2) (by norm_num) (by norm_num) (by decide) (by norm_num)
  have second : (3:ℝ)^(3/2:ℝ) ≤ 5.196153 := by
    simpa using rpow_bound (x:=3) (u:=5.196153) (m:=3) (n:=2) (by norm_num) (by norm_num) (by decide) (by norm_num)
  have third : (3:ℝ)^(11/4:ℝ) ≤ 20.51623 := by
    simpa using rpow_bound (x:=3) (u:=20.51623) (m:=11) (n:=4) (by norm_num) (by norm_num) (by decide) (by norm_num)
  exact ⟨by linarith only [first],by linarith only [second],by linarith only [third]⟩

theorem folded_wheel_caps :
    2*(4000:ℝ)^(-1/2:ℝ) ≤ 0.032 ∧ 0.8*(4000:ℝ)^(-5/4:ℝ) ≤ 0.000026 := by
  have d : (4000:ℝ)^(-1/2:ℝ) ≤ 0.016 := by
    simpa using inverse_rpow_bound (x:=4000) (u:=0.016) (m:=1) (n:=2)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
  have u : (4000:ℝ)^(-5/4:ℝ) ≤ 0.0000325 := by
    simpa using inverse_rpow_bound (x:=4000) (u:=0.0000325) (m:=5) (n:=4)
      (by norm_num) (by norm_num) (by decide) (by norm_num)
  exact ⟨by linarith only [d],by linarith only [u]⟩

private theorem fourth2048 : (2048:ℝ)^(1/4:ℝ) = dyad (11/4) := by
  have p : (2048:ℝ) = (2:ℝ)^((11:ℕ):ℝ) := by rw [rpow_natCast]; norm_num
  rw [p, ←rpow_mul (by norm_num : (0:ℝ)≤2)]
  norm_num [dyad]

theorem positive_multiplier_eq (h : ℝ) : h*log 2/4*24.6*(2048:ℝ)^(1/4:ℝ)*dyad (-1/4)*
    (0.4851:ℝ)^(-5/4:ℝ) = positiveMultiplier h := by
  have q : (2048:ℝ)^(1/4:ℝ)*dyad (-1/4) = 4*sqrt 2 := by
    rw [fourth2048]
    unfold dyad
    rw [←rpow_add (by norm_num : (0:ℝ)<2),show (11/4+ -1/4:ℝ)=2+1/2 by norm_num,
      rpow_add (by norm_num : (0:ℝ)<2),rpow_two,sqrt_eq_rpow]
    norm_num
  calc
    _ = (h*log 2/4*24.6)*((2048:ℝ)^(1/4:ℝ)*dyad (-1/4))*(0.4851:ℝ)^(-5/4:ℝ) := by ring
    _ = _ := by rw [q,positiveMultiplier]; unfold lambda; ring

theorem inverse_multiplier_eq (h : ℝ) : h*log 2/4*15.2*(2048:ℝ)^(1/4:ℝ)*dyad (1/4)/0.4851 =
    inverseMultiplier h := by
  have q : (2048:ℝ)^(1/4:ℝ)*dyad (1/4) = 8 := by
    rw [fourth2048]
    unfold dyad
    rw [←rpow_add (by norm_num : (0:ℝ)<2),show (11/4+1/4:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
    norm_num
  calc
    _ = (h*log 2/4*15.2)*((2048:ℝ)^(1/4:ℝ)*dyad (1/4))/0.4851 := by ring
    _ = _ := by rw [q,inverseMultiplier]; unfold lambda; ring

#print axioms anchored
#print axioms scalar_price_bound
#print axioms folded_quotient_caps
#print axioms folded_wheel_caps
#print axioms positive_multiplier_eq
#print axioms inverse_multiplier_eq
#print axioms scalar_price_le_envelope
#print axioms scalar_price_plus_high
#print axioms low_scalar_to_envelope
#print axioms comparison_ray
#print axioms window_positive_cap
#print axioms window_inverse_cap
#print axioms ray_envelope_bound
#print axioms add_high_mark

end
end OppermannP2.HeadTailLowScalar
