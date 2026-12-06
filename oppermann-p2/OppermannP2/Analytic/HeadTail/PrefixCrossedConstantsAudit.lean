import OppermannP2.Analytic.ScoreSieveDirectedTranscendentals

/-! Scalar cushions shared by the three physical moment sums. These
certificates are checked once at the bottom of the ray. -/

namespace OppermannP2.PrefixCrossedConstantsAudit

open Real OppermannP2.ScoreSieveDirectedTranscendentals

set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

private abbrev certScale : ℕ := 10^25

/-- A single interval evaluation reused for the geometric constants and
for the decaying powers at the bottom of the ray. -/
theorem dyadic_negative_cap (q u : ℚ) (sign : q≤0)
    (domain : |(q*0.6931471803)/(2^7:ℚ)|≤1)
    (bound : (expUpper (q*0.6931471803) 7 20 certScale:ℚ)/certScale≤u) :
    (2:ℝ)^(q:ℝ) ≤ (u:ℝ) := by
  have h : (q:ℝ)≤0 := by exact_mod_cast sign
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have ex := mul_le_mul_of_nonpos_right log_two_gt_d9.le h
  have en := expUpper_sound (q*0.6931471803) 7 20 certScale (by decide +kernel) (by decide +kernel) domain
  have bn : (((expUpper (q*0.6931471803) 7 20 certScale:ℚ)/certScale:ℚ):ℝ) ≤ (u:ℝ) := Rat.cast_le.mpr bound
  push_cast at en bn
  exact (exp_le_exp.mpr ex).trans (by simpa only [mul_comm (q:ℝ)] using en.trans bn)

theorem dyadic_positive_cap (q u : ℚ) (sign : 0≤q)
    (domain : |(q*0.6931471808)/(2^7:ℚ)|≤1)
    (bound : (expUpper (q*0.6931471808) 7 20 certScale:ℚ)/certScale≤u) :
    (2:ℝ)^(q:ℝ) ≤ (u:ℝ) := by
  have h : 0≤(q:ℝ) := by exact_mod_cast sign
  rw [rpow_def_of_pos (by norm_num : (0:ℝ)<2)]
  have ex := mul_le_mul_of_nonneg_right log_two_lt_d9.le h
  have en := expUpper_sound (q*0.6931471808) 7 20 certScale (by decide +kernel) (by decide +kernel) domain
  have bn : (((expUpper (q*0.6931471808) 7 20 certScale:ℚ)/certScale:ℚ):ℝ) ≤ (u:ℝ) := Rat.cast_le.mpr bound
  push_cast at en bn
  exact (exp_le_exp.mpr ex).trans (by simpa only [mul_comm (q:ℝ)] using en.trans bn)

private theorem inverse_gap_cap {x c k : ℝ} (hx : x≤c) (hc : c<1)
    (kn : (1-c)⁻¹≤k) : (1-x)⁻¹≤k :=
  (inv_anti₀ (sub_pos.mpr hc) (sub_le_sub_left hx 1)).trans kn

theorem geometric_half : (1-(2:ℝ)^(-1/2:ℝ))⁻¹ ≤ 3.41422 := by
  have h := dyadic_negative_cap (-1/2) 0.7071069 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact inverse_gap_cap (by exact_mod_cast h : (2:ℝ)^(-1/2:ℝ)≤0.7071069)
    (by norm_num) (by norm_num)

theorem geometric_quarter : (1-(2:ℝ)^(-1/4:ℝ))⁻¹ ≤ 6.2853 := by
  have h := dyadic_negative_cap (-1/4) 0.840897 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact inverse_gap_cap (by exact_mod_cast h : (2:ℝ)^(-1/4:ℝ)≤0.840897)
    (by norm_num) (by norm_num)

theorem geometric_five_quarters : (1-(2:ℝ)^(-5/4:ℝ))⁻¹ ≤ 1.72548 := by
  have h := dyadic_negative_cap (-5/4) 0.4204484 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact inverse_gap_cap (by exact_mod_cast h : (2:ℝ)^(-5/4:ℝ)≤0.4204484)
    (by norm_num) (by norm_num)

theorem geometric_three_halves : (1-(2:ℝ)^(-3/2:ℝ))⁻¹ ≤ 1.54693 := by
  have h := dyadic_negative_cap (-3/2) 0.3535534 (by decide +kernel) (by decide +kernel) (by decide +kernel)
  exact inverse_gap_cap (by exact_mod_cast h : (2:ℝ)^(-3/2:ℝ)≤0.3535534)
    (by norm_num) (by norm_num)

theorem height_log_window {h : ℝ} (height : 1821≤h) :
    1262≤h*log 2 ∧ h*log 2≤1263*(h/1821) := by
  have l0 : 0<log (2:ℝ) := log_pos (by norm_num)
  have h0 : 0≤h := by linarith only [height]
  have lower := mul_le_mul_of_nonneg_right log_two_gt_d9.le (show (0:ℝ)≤1821 by norm_num)
  have upper := mul_le_mul_of_nonneg_right log_two_lt_d9.le (show (0:ℝ)≤1821 by norm_num)
  constructor
  · have inc := mul_le_mul_of_nonneg_right height l0.le
    linarith only [lower,inc]
  · have fac : 1821*log (2:ℝ)≤1263 := by linarith only [upper]
    have co := mul_le_mul_of_nonneg_right fac (div_nonneg h0 (by norm_num : (0:ℝ)≤1821))
    convert co using 1 <;> ring

private theorem comparison_anchor : log (1104*(1821*log 2))≤(5.55-1.02)/0.32 := by
  have upper := mul_le_mul_of_nonneg_left (height_log_window (h:=1821) le_rfl).2 (by norm_num : (0:ℝ)≤1104)
  have c : (1104:ℝ)*(1821*log 2)≤1104*1263 := by simpa using upper
  have h := expLower_sound (14.15625:ℚ) 7 20 certScale (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have numeric : (1104*1263:ℚ)≤((expUpper (-14.15625) 7 20 certScale:ℚ)/certScale)⁻¹ := by decide +kernel
  have step : (1104*1263:ℝ)≤((expUpper (-14.15625) 7 20 certScale:ℝ)/certScale)⁻¹ := by
    have z : ((1104*1263:ℚ):ℝ)≤((((expUpper (-14.15625) 7 20 certScale:ℚ)/certScale)⁻¹:ℚ):ℝ) := Rat.cast_le.mpr numeric
    push_cast at z
    simpa only [certScale,Nat.cast_pow,Nat.cast_ofNat] using z
  have lt : 0<(1104:ℝ)*(1821*log 2) := by positivity
  have con := c.trans (step.trans h)
  have logCompare := log_le_log lt con
  rw [log_exp] at logCompare
  norm_num at logCompare ⊢
  exact logCompare

/-- The comparison fee grows at most by one factor of the height
ratio. There is no need to assume an upper height. -/
theorem comparison_ray {h : ℝ} (height : 1821≤h) :
    1.02+0.32*log (1104*(h*log 2)) ≤ 5.55*(h/1821) := by
  have hp : 0<h/1821 := by positivity
  have lb : 1≤h/1821 := (le_div_iff₀ (by norm_num : (0:ℝ)<1821)).mpr (by simpa using height)
  rw [show (1104:ℝ)*(h*log 2)=(1104*(1821*log 2))*(h/1821) by ring,
    log_mul (by positivity) hp.ne']
  have cap := log_le_sub_one_of_pos hp
  linarith only [comparison_anchor,cap,lb]

theorem log_three_lower : (1.0986:ℝ) ≤ log 3 := by
  have h := (log_bounds 3 1 40 (by decide +kernel)).1
  have n : (1.0986:ℚ)≤logLower 3 1 40 := by decide +kernel
  have z : ((1.0986:ℚ):ℝ)≤(logLower 3 1 40:ℝ) := Rat.cast_le.mpr n
  norm_num at z h ⊢
  exact z.trans h

/-- The row charge span over a dyadic physical row, after division by
the number of possible single triangular-shift values. -/
theorem span_ray {h : ℝ} (height : 1821≤h) :
    1+1387/(h*log 2)+(0.175+log 2/(h*log 2))/log 3 ≤ 2.27 := by
  have L := (height_log_window height).1
  have Lpos : 0<h*log (2:ℝ) := by linarith only [L]
  have p1 : (1387:ℝ)/(h*log 2)≤1387/1262 :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) L
  have p2 : log (2:ℝ)/(h*log 2)≤0.69314719/1262 := calc
    _ ≤ 0.69314719/(h*log 2) := div_le_div_of_nonneg_right (by linarith only [log_two_lt_d9]) Lpos.le
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) L
  have p3 : (0.175+log (2:ℝ)/(h*log 2))/log 3≤(0.175+0.69314719/1262)/1.0986 := calc
    _ ≤ (0.175+0.69314719/1262)/log 3 :=
      div_le_div_of_nonneg_right (add_le_add le_rfl p2) ((by norm_num : (0:ℝ)≤1.0986).trans log_three_lower)
    _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) log_three_lower
  linarith only [p1,p3]

#print axioms geometric_half
#print axioms geometric_quarter
#print axioms geometric_five_quarters
#print axioms geometric_three_halves
#print axioms comparison_ray
#print axioms span_ray

end OppermannP2.PrefixCrossedConstantsAudit
