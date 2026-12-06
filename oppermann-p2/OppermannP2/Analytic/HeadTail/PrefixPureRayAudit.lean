import OppermannP2.Analytic.HeadTail.PrefixPurePriceAudit

/-! Scalar anchor for the pure marked rectangles after the homogeneous
diagonal has been collected. -/

namespace OppermannP2.PrefixPureRay
open Real Finset
open ScoreSievePrefixBoxMomentsExperiment

noncomputable section

private theorem exp_diag_anchor :
    (2:ℝ)^(-((1:ℝ)/58)*1821) ≤ 0.773/(2:ℝ)^31 := by
  have power : (2:ℝ)^(-(3/8:ℝ)) ≤ 0.773 := by
    apply le_of_pow_le_pow_left₀ (n:=8) (by decide) (by norm_num)
    rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ)≤2)]
    rw [show (-(3/8:ℝ)) * ((8:ℕ):ℝ) = -3 by norm_num, rpow_neg (by norm_num : (0:ℝ)≤2)]
    rw [show (3:ℝ)=((3:ℕ):ℝ) by norm_num,rpow_natCast]
    norm_num
  calc
    _ ≤ (2:ℝ)^(-((31:ℕ):ℝ)+(-(3/8:ℝ))) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = (2:ℝ)^(-(3/8:ℝ))/(2:ℝ)^31 := by
      rw [rpow_add (by norm_num : (0:ℝ)<2),rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right power (by positivity)

private theorem exp_minor_anchor :
    (2:ℝ)^(-(0.040625:ℝ)*1821) ≤ 1/(2:ℝ)^72 := by
  calc
    _ ≤ (2:ℝ)^(-((72:ℕ):ℝ)) :=
      rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    _ = _ := by rw [rpow_neg (by norm_num : (0:ℝ)≤2),rpow_natCast,one_div]

/-- The diagonal logarithmic factor grows by at most a single power
of height. This bound already uses the narrower pure short axis. -/
theorem gcd_log_cap {h L : ℝ} (height : 1821≤h) (hL : L≤1263*(h/1821))
    {v : ℝ} (short : v≤0.0875*L) :
    sqrt (2*(4+v/2)) ≤ 10.9*(h/1821) := by
  have one : 1≤h/1821 := (one_le_div (by norm_num)).mpr height
  have grow := mul_nonneg (show 0≤ h/1821 by linarith) (sub_nonneg.mpr one)
  apply (sqrt_le_iff).2
  refine ⟨by positivity, ?_⟩
  nlinarith only [one, grow, mul_le_mul_of_nonneg_left hL (show (0:ℝ)≤0.0875 by norm_num), short]

def fee (h J w : ℝ) : ℝ :=
  (h*log 2)*J*w * ((10.05*10.9/0.4851)*(h/1821)*(0.0875*h+1)*(2:ℝ)^(-((1:ℝ)/58)*h) +
    1400*(h+1)^2*(2:ℝ)^(-(0.040625:ℝ)*h))

/-- One scalar anchor closes the relaxed homogeneous pure price.
The weight combines the mark fee and its prime Cauchy norm. -/
theorem fee_le {h J w : ℝ} (height : 1821≤h)
    (j0 : 0≤J) (jCap : J≤5.55*(h/1821)) (w0 : 0≤w) (wCap : w≤0.061) :
    fee h J w ≤ 0.0056 := by
  let y := h/1821
  have y1 : 1≤y := (one_le_div (by norm_num)).mpr height
  have yp : 0<y := zero_lt_one.trans_le y1
  have hg : 0<h := by linarith only [height]
  have hEq : h=1821*y := by dsimp [y]; ring
  have L0 : 0≤h*log 2 := by positivity
  have LC : h*log 2≤1263*y := by
    have cap := mul_le_mul_of_nonneg_left log_two_lt_d9.le hg.le
    nlinarith only [cap,hEq,y1]
  have row : 0.0875*h+1 ≤ 161*y := by linarith only [hEq,y1]
  have boxes : h+1 ≤ 1822*y := by linarith only [hEq,y1]
  have boxSq := pow_le_pow_left₀ (show 0≤h+1 by positivity) boxes 2
  have growth := mul_le_mul (mul_le_mul LC jCap j0 (by positivity)) wCap w0 (by positivity)
  have dg : y^4*(2:ℝ)^(-((1:ℝ)/58)*h) ≤ (2:ℝ)^(-((1:ℝ)/58)*1821) := by
    simpa only [y,neg_div] using (anchored_decay height (rate:=-1/58) (by norm_num) 4 le_rfl)
  have ming := anchored_decay height (rate:=-0.040625) (by norm_num) 4 le_rfl
  have D0 : 0≤(10.05*10.9/0.4851)*y*(0.0875*h+1)*(2:ℝ)^(-((1:ℝ)/58)*h) := by positivity
  have N0 : 0≤1400*(h+1)^2*(2:ℝ)^(-(0.040625:ℝ)*h) := by positivity
  have first := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left row (show 0≤(10.05*10.9/0.4851)*y by positivity))
    (show 0≤(2:ℝ)^(-((1:ℝ)/58)*h) by positivity)
  have second := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left boxSq (show (0:ℝ)≤1400 by norm_num))
    (show 0≤(2:ℝ)^(-(0.040625:ℝ)*h) by positivity)
  calc
    _ ≤ ((1263*y)*(5.55*y)*0.061) *
        (((10.05*10.9/0.4851)*y*(161*y)*(2:ℝ)^(-((1:ℝ)/58)*h)) +
          1400*(1822*y)^2*(2:ℝ)^(-(0.040625:ℝ)*h)) :=
      mul_le_mul growth (add_le_add first second) (add_nonneg D0 N0) (by positivity)
    _ =
        (1263*5.55*0.061*10.05*10.9*161/0.4851)*(y^4*(2:ℝ)^(-((1:ℝ)/58)*h)) +
        (1263*5.55*0.061*1400*1822^2)*(y^4*(2:ℝ)^(-(0.040625:ℝ)*h)) := by ring
    _ ≤ (1263*5.55*0.061*10.05*10.9*161/0.4851)*(0.773/(2:ℝ)^31) +
        (1263*5.55*0.061*1400*1822^2)*(1/(2:ℝ)^72) := add_le_add
      (mul_le_mul_of_nonneg_left (dg.trans exp_diag_anchor) (by norm_num))
      (mul_le_mul_of_nonneg_left (ming.trans exp_minor_anchor) (by norm_num))
    _ ≤ _ := by norm_num

#print axioms gcd_log_cap
#print axioms fee_le

end
end OppermannP2.PrefixPureRay
