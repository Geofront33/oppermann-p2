import LegendreP2.FullScoreEnvelope

/-! Rational bounds for the Oppermann tail envelopes.  These use the
half-interval normalization and the original profile's comparison costs.
The decay proof is adapted from LegendreP2.FullScoreEnvelope. -/

namespace OppermannP2.TailEnvelope
open Real

noncomputable section

private abbrev comparisons := LegendreP2.FullScore.comparisons

def coefficient (L j : ℝ) :=
  (31/250*L/(14/25))*2.63*L*(24*55*(1.5001+0.062*L)^2*j^3+2*(44+2.4*L)*j)

def envelope (L : ℝ) := coefficient L (comparisons L)*exp (-L/58)

private theorem comparisons_start : comparisons 2490 ≤ 6.1052 := by
  have t : (10 : ℝ) ≤ exp 2.3026 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 2.3026) (by norm_num) 12)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  have u : log (10 : ℝ) ≤ 2.3026 := (Real.log_le_iff_le_exp (by norm_num)).mpr t
  have h : log (4 * (2490 : ℝ)) ≤ log ((10 : ℝ) ^ 4) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold comparisons LegendreP2.FullScore.comparisons
  linarith only [u,h]

private theorem endpoint : coefficient 2490 6.1052*exp (-2490/58)<0.00598 := by
  let r:ℝ:=2490/(58*64)
  have h : (1.95579:ℝ)≤exp r := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x:=r) (by norm_num [r]) 8)
    norm_num [r,Finset.sum_range_succ,Nat.factorial_succ]
  have high:=pow_le_pow_left₀ (by norm_num : 0≤(1.95579:ℝ)) h 64
  rw [←exp_nat_mul] at high
  have eq : (-2490/58:ℝ)=-((64:ℕ)*r) := by norm_num [r]
  rw [eq,exp_neg,←div_eq_mul_inv,div_lt_iff₀ (exp_pos _)]
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left high (by norm_num))
  norm_num [coefficient]

private theorem grows {a L : ℝ} (ha : 1≤a) (hL : a≤L) :
    coefficient L (comparisons L)≤coefficient a (comparisons a)*(L/a)^7 := by
  let x:=L/a
  have ap : 0<a:=by linarith
  have hx : 1≤x:=(one_le_div ap).mpr hL
  have ca : 0≤comparisons a:=by
    unfold comparisons LegendreP2.FullScore.comparisons
    linarith [Real.log_nonneg (show 1 ≤ 4 * a by linarith)]
  have cl : 0≤comparisons L:=by
    unfold comparisons LegendreP2.FullScore.comparisons
    linarith [Real.log_nonneg (show 1 ≤ 4 * L by linarith)]
  have first := LegendreP2.FullScore.comparison_ratio ha hL
  change comparisons L≤comparisons a*x at first
  have iden : L=a*x := by dsimp [x];field_simp
  have markedSize : 1.5001+0.062*L ≤ (1.5001+0.062*a)*x := by nlinarith only [iden,hx]
  have size : 44+2.4*L≤(44+2.4*a)*x:=by nlinarith only [iden,hx]
  have p47 : x^4≤x^7:=pow_le_pow_right₀ hx (by decide)
  unfold coefficient
  calc
    _ ≤ (31/250*(a*x)/(14/25))*2.63*(a*x)*(24*55*((1.5001+0.062*a)*x)^2*(comparisons a*x)^3+
        2*((44+2.4*a)*x)*(comparisons a*x)) := by
      rw [←iden]
      have lp : 0<L:=by linarith
      gcongr
    _ = ((31/250*a/(14/25))*2.63*a*24*55*(1.5001+0.062*a)^2*(comparisons a)^3)*x^7+
        ((31/250*a/(14/25))*2.63*a*2*(44+2.4*a)*(comparisons a))*x^4 := by ring
    _ ≤ _ := by
      change _≤((31/250*a/(14/25))*2.63*a*(24*55*(1.5001+0.062*a)^2*(comparisons a)^3+2*(44+2.4*a)*comparisons a))*x^7
      nlinarith only [mul_le_mul_of_nonneg_left p47 (show 0≤(31/250*a/(14/25))*2.63*a*2*(44+2.4*a)*comparisons a by positivity)]

/-- Beyond log-height 2490 the degree-seven growth is absorbed by the exponential. -/
theorem envelope_decay {a L : ℝ} (ha : 2490≤a) (hL : a≤L) :
    envelope L ≤ envelope a * exp (-(L-a)/70) := by
  have ap : 0<a:=by linarith
  have p:=grows (by linarith : 1≤a) hL
  have bound : L/a≤exp ((L-a)/a) := by
    have b:=Real.add_one_le_exp ((L-a)/a)
    rwa [show (L-a)/a+1=L/a by field_simp;ring] at b
  have ep:=pow_le_pow_left₀ (div_nonneg (by linarith) ap.le) bound 7
  rw [←exp_nat_mul] at ep
  have decline : 7*((L-a)/a)+(-L/58)≤ -a/58 + (-(L-a)/70) := by
    have d:=div_le_div_of_nonneg_left (sub_nonneg.mpr hL) (by norm_num : (0:ℝ)<2490) ha
    linarith only [d,hL]
  have j0 : 0≤comparisons a:=by
    unfold comparisons LegendreP2.FullScore.comparisons
    linarith [Real.log_nonneg (show 1 ≤ 4 * a by linarith)]
  have c0 : 0≤coefficient a (comparisons a):=by unfold coefficient;positivity
  unfold envelope
  calc
    _ ≤ coefficient a (comparisons a)*exp (7*((L-a)/a))*exp (-L/58) :=
      mul_le_mul_of_nonneg_right (p.trans (mul_le_mul_of_nonneg_left ep c0)) (exp_pos _).le
    _ = coefficient a (comparisons a)*exp (7*((L-a)/a)+(-L/58)) := by rw [exp_add];ring
    _ ≤ coefficient a (comparisons a)*exp (-a/58 + (-(L-a)/70)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr decline) c0
    _ = _ := by rw [exp_add, mul_assoc]

theorem antitone : AntitoneOn envelope (Set.Ici 2490) := by
  intro a ha L _ hL
  change 2490≤a at ha
  have log_nonneg := Real.log_nonneg (show 1≤4*a by linarith)
  have j : 0≤comparisons a := by unfold comparisons LegendreP2.FullScore.comparisons; linarith
  have nonneg : 0≤envelope a := by unfold envelope coefficient; positivity
  apply (envelope_decay ha hL).trans
  exact mul_le_of_le_one_right nonneg (exp_le_one_iff.mpr (by linarith))


theorem envelope_lt {L : ℝ} (hL : 2490≤L) : envelope L<0.00598 := by
  have start:=antitone (a:=2490) (b:=L) (show (2490:ℝ)≤2490 from le_rfl) hL hL
  apply lt_of_le_of_lt start
  apply lt_of_le_of_lt _ endpoint
  unfold envelope coefficient
  have h:=comparisons_start
  have c0 : 0≤comparisons 2490 := by
    unfold comparisons LegendreP2.FullScore.comparisons
    exact add_nonneg (by norm_num) (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
  gcongr

theorem envelope_after_3000 {L : ℝ} (hL : 3000≤L) : envelope L < 0.00001 := by
  have large : (610:ℝ) ≤ exp 7 := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x:=7) (by norm_num) 8)
    norm_num [Finset.sum_range_succ,Nat.factorial_succ]
  calc
    envelope L ≤ envelope 2490 * exp (-(L-2490)/70) :=
      envelope_decay le_rfl (by linarith)
    _ < 0.00598 * exp (-(L-2490)/70) :=
      mul_lt_mul_of_pos_right (envelope_lt le_rfl) (exp_pos _)
    _ ≤ 0.00598 * exp (-7) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
    _ ≤ 0.00001 := by
      rw [exp_neg, ←div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
      linarith only [large]

/-- The polynomial multiplying the exponential in (A7). -/
def largeCoefficient (L : ℝ) : ℝ :=
  7 * L / 4 * (0.27 * L)^5 * (0.38 * L) * (0.70 * L) * 100 * (1 + L)

private theorem large_endpoint :
    largeCoefficient 8900 * exp (65.2 - 8900 / 58) < 0.00011055 := by
  let r : ℝ := (8900 / 58 - 65.2) / 256
  have base : (1.411594373 : ℝ) ≤ exp r := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := r) (by norm_num [r]) 9)
    norm_num [r, Finset.sum_range_succ, Nat.factorial_succ]
  have high := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1.411594373) base 256
  rw [← exp_nat_mul] at high
  have exponent : (65.2 - 8900 / 58 : ℝ) = -((256 : ℕ) * r) := by norm_num [r]
  rw [exponent, exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (exp_pos _)]
  exact (by norm_num [largeCoefficient] :
    largeCoefficient 8900 < 0.00011055 * (1.411594373 : ℝ)^256).trans_le
      (mul_le_mul_of_nonneg_left high (by norm_num))

theorem large_envelope_lt {L : ℝ} (hL : 8900 ≤ L) :
    largeCoefficient L * exp (65.2 - L / 58) < 0.00011055 := by
  let t := (L - 8900) / 8900
  have t0 : 0 ≤ t := div_nonneg (sub_nonneg.mpr hL) (by norm_num)
  have growth := Real.add_one_le_exp t
  have size : L ≤ 8900 * exp t := by dsimp [t] at growth; linarith
  have sizePlus : 1 + L ≤ 8901 * exp t := by
    have one : 1 ≤ exp t := Real.one_le_exp_iff.mpr t0
    linarith only [size, one]
  have shape (x : ℝ) :
      largeCoefficient x = (7/4 * 0.27^5 * 0.38 * 0.70 * 100) * x^8 * (1 + x) := by
    unfold largeCoefficient
    ring
  have poly : largeCoefficient L ≤ largeCoefficient 8900 * exp (9 * t) := by
    have expPow : exp (9 * t) = (exp t)^9 := by rw [← exp_nat_mul]; norm_num
    rw [shape L, shape 8900, expPow]
    calc
      _ ≤ (7/4 * 0.27^5 * 0.38 * 0.70 * 100) * (8900 * exp t)^8 *
          (8901 * exp t) := by
        have hL0 : 0 ≤ L := by linarith
        gcongr
      _ = _ := by rw [mul_pow]; ring
  have decay : 9 * t + (65.2 - L / 58) ≤ 65.2 - 8900 / 58 := by dsimp [t]; linarith
  calc
    _ ≤ largeCoefficient 8900 * exp (9 * t) * exp (65.2 - L / 58) :=
      mul_le_mul_of_nonneg_right poly (exp_pos _).le
    _ = largeCoefficient 8900 * exp (9 * t + (65.2 - L / 58)) := by rw [exp_add]; ring
    _ ≤ largeCoefficient 8900 * exp (65.2 - 8900 / 58) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr decay) (by norm_num [largeCoefficient])
    _ < _ := large_endpoint

end

end OppermannP2.TailEnvelope
