import OppermannP2.Analytic.SchoenfeldUpstream
import OppermannP2.Analytic.JointDusart
import OppermannP2.HalfGreavesMarks

/-! Partial summation with the checked Schoenfeld estimate supplies the
coarser reciprocal mass budgets at large finite prime arguments. -/

namespace OppermannP2.SchoenfeldUpstream

open Finset Real Chebyshev MeasureTheory LegendreP2
open LegendreP2.DusartReduction
open private JointDusart.log_pow_div_sqrt JointDusart.psi_sub_theta_uniform from
  OppermannP2.Analytic.JointDusartTail OppermannP2.Analytic.JointDusart
open private JointDusart.tailDensity JointDusart.tail_derivative from OppermannP2.Analytic.JointDusartTail
open private psi_bound from OppermannP2.Analytic.SchoenfeldUpstream

noncomputable section

private theorem log_base_lower : (24:ℝ) ≤ log ((2:ℝ)^36) := by
  rw [log_pow]
  norm_num
  linarith only [log_two_gt_d9]

private theorem log_base_upper : log ((2:ℝ)^36) ≤ 25 := by
  rw [log_pow]
  norm_num
  linarith only [log_two_lt_d9]

private theorem log_base32_lower : (22:ℝ) ≤ log ((2:ℝ)^32) := by
  rw [log_pow]
  norm_num
  linarith only [log_two_gt_d9]

theorem theta_sqrt_log32 (rh : RiemannHypothesis) {x : ℝ} (hx : (2:ℝ)^32 ≤ x) :
    |E x| ≤ sqrt x*(log x)^2/10 := by
  have one : (1:ℝ) ≤ x := (by norm_num : (1:ℝ) ≤ 2^32).trans hx
  have lg := log_base32_lower.trans (log_le_log (by positivity : (0:ℝ) < 2^32) hx)
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 22) lg 2
  have hπ : (25:ℝ) ≤ 8*π := by linarith only [pi_gt_d2]
  have ps := (psi_bound rh hx).trans
    (div_le_div_of_nonneg_left (by positivity) (by norm_num) hπ)
  calc
    |E x| = |theta x-x| := rfl
    _ ≤ |theta x-psi x|+|psi x-x| := abs_sub_le _ _ _
    _ ≤ 16.2*sqrt x+sqrt x*(log x)^2/25 := by
      rw [abs_sub_comm (theta x)]
      exact add_le_add (JointDusart.psi_sub_theta_uniform one) ps
    _ = sqrt x*(16.2+(log x)^2/25) := by ring
    _ ≤ sqrt x*((log x)^2/10) :=
      mul_le_mul_of_nonneg_left (by linarith only [sq]) (sqrt_nonneg _)
    _ = _ := by ring

theorem theta_sqrt_log36 (rh : RiemannHypothesis) {x : ℝ} (hx : (2:ℝ)^36 ≤ x) :
    |E x| ≤ sqrt x*(log x)^2/10 :=
  theta_sqrt_log32 rh ((by norm_num : (2:ℝ)^32 ≤ 2^36).trans hx)

private theorem endpoint_error (rh : RiemannHypothesis) {t : ℝ}
    (ht : (2:ℝ)^32 ≤ t) : |g t*E t| ≤ (log t/sqrt t)/10 := by
  have t1 := (by norm_num : (1:ℝ) < 2^32).trans_le ht
  have tp := zero_lt_one.trans t1
  have lt := log_pos t1
  have st := sqrt_pos.mpr tp
  have gn : 0 ≤ g t := by unfold g; positivity
  rw [abs_mul,abs_of_nonneg gn]
  apply (mul_le_mul_of_nonneg_left (theta_sqrt_log32 rh ht) gn).trans_eq
  unfold g
  field_simp
  exact sq_sqrt tp.le

/-- The full reciprocal-prime difference for any two endpoints from
2^36 onward, without a restriction on their ratio. -/
theorem reciprocal_schoenfeld (rh : RiemannHypothesis) {a b : ℝ}
    (ha : (2:ℝ)^36 ≤ a) (hab : a ≤ b) : |D b-D a| ≤ 0.43*(log a/sqrt a) := by
  have a1 := (by norm_num : (1:ℝ) < 2^36).trans_le ha
  have ap := zero_lt_one.trans a1
  have bp := ap.trans_le hab
  have aLog := log_base_lower.trans (log_le_log (by positivity : (0:ℝ) < 2^36) ha)
  have bLog := aLog.trans (log_le_log ap hab)
  have logs := JointDusart.log_pow_div_sqrt (k:=1) (by decide) ap
    ((by norm_num : (2:ℝ)*(1:ℕ) ≤ 24).trans aLog) hab
  simp only [pow_one] at logs
  have density : ContinuousOn JointDusart.tailDensity (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tp := ap.trans_le ht.1
    unfold JointDusart.tailDensity
    fun_prop (disch := positivity)
  have integral := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun t => -JointDusart.tailRadius t) (f' := JointDusart.tailDensity) (a:=a) (b:=b)
    (fun t ht => JointDusart.tail_derivative (ap.trans_le ((Set.uIcc_of_le hab) ▸ ht).1))
      density.intervalIntegrable
  have ibound : |∫ t in a..b,kernel t*E t| ≤ 2*JointDusart.tailRadius a := by
    calc
      _ ≤ ∫ t in a..b, |kernel t*E t| := intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ t in a..b, 2*JointDusart.tailDensity t := by
        apply intervalIntegral.integral_mono_on hab (JointDusart.kernel_integrable a1 hab).abs
          (density.intervalIntegrable.const_mul 2)
        intro t ht
        have tp := ap.trans_le ht.1
        have lt := log_pos (a1.trans_le ht.1)
        have st := sqrt_pos.mpr tp
        have kn : 0 ≤ kernel t := by unfold kernel; positivity
        rw [abs_mul,abs_of_nonneg kn]
        apply (mul_le_mul_of_nonneg_left (theta_sqrt_log36 rh (ha.trans ht.1)) kn).trans_eq
        unfold kernel JointDusart.tailDensity
        field_simp
        nlinarith only [sq_sqrt tp.le, congrArg (fun z : ℝ => z*log t) (sq_sqrt tp.le)]
      _ = 2*JointDusart.tailRadius a - 2*JointDusart.tailRadius b := by
        rw [intervalIntegral.integral_const_mul, integral]
        ring
      _ ≤ _ := by
        have nonneg : 0 ≤ JointDusart.tailRadius b := by unfold JointDusart.tailRadius; positivity
        linarith only [nonneg]
  have radius : 2*JointDusart.tailRadius a ≤ 0.23*(log a/sqrt a) := by
    unfold JointDusart.tailRadius
    have sa := sqrt_pos.mpr ap
    calc
      2*((log a+3)/(10*sqrt a)) = ((log a+3)/5)/sqrt a := by ring
      _ ≤ (0.23*log a)/sqrt a :=
        div_le_div_of_nonneg_right (by linarith only [aLog]) sa.le
      _ = 0.23*(log a/sqrt a) := by ring
  rw [difference a1 hab]
  calc
    _ ≤ (|g b*E b|+|g a*E a|)+|∫ t in a..b,kernel t*E t| :=
      (abs_add_le _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ ((log b/sqrt b)/10+(log a/sqrt a)/10)+0.23*(log a/sqrt a) :=
      add_le_add (add_le_add (endpoint_error rh ((by norm_num : (2:ℝ)^32 ≤ 2^36).trans (ha.trans hab)))
        (endpoint_error rh ((by norm_num : (2:ℝ)^32 ≤ 2^36).trans ha)))
        (ibound.trans radius)
    _ ≤ _ := by linarith only [logs]

/-- Two endpoint errors and the full integral of the reciprocal kernel,
with no sign requirement for the Chebyshev error. -/
theorem short_reciprocal_schoenfeld (rh : RiemannHypothesis)
    {a b : ℝ} (ha : (2:ℝ)^32 ≤ a) (hab : a ≤ b) (width : log (b/a) ≤ 1/2) :
    |D b-D a| ≤ 0.26*(log a/sqrt a) := by
  have a1 := (by norm_num : (1:ℝ) < 2^32).trans_le ha
  have ap := zero_lt_one.trans a1
  have bp := ap.trans_le hab
  have aLog := log_base32_lower.trans (log_le_log (by positivity : (0:ℝ) < 2^32) ha)
  let M := log a/sqrt a
  have mNonneg : 0 ≤ M := by unfold M; positivity
  have envelope {t : ℝ} (atLeast : a ≤ t) : log t/sqrt t ≤ M := by
    have h := JointDusart.log_pow_div_sqrt (k:=1) (by decide) ap
      ((by norm_num : (2:ℝ)*(1:ℕ) ≤ 22).trans aLog) atLeast
    simpa only [pow_one] using h
  have endpoint {t : ℝ} (ht : a ≤ t) : |g t*E t| ≤ M/10 :=
    (endpoint_error rh (ha.trans ht)).trans
      (div_le_div_of_nonneg_right (envelope ht) (by norm_num))
  have atPoint {t : ℝ} (ht : t ∈ Set.Icc a b) :
      |kernel t*E t| ≤ (21/200:ℝ)*M*t⁻¹ := by
    have tp := ap.trans_le ht.1
    have lt := log_pos (a1.trans_le ht.1)
    have st := sqrt_pos.mpr tp
    have kn : 0 ≤ kernel t := by unfold kernel; positivity
    have tLog := aLog.trans (log_le_log ap ht.1)
    have numerator : (log t+1)/sqrt t ≤ (21/20:ℝ)*M := by
      have e : log t+1 ≤ (21/20:ℝ)*log t := by linarith only [tLog]
      calc
        _ ≤ ((21/20:ℝ)*log t)/sqrt t := div_le_div_of_nonneg_right e st.le
        _ = (21/20:ℝ)*(log t/sqrt t) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (envelope ht.1) (by norm_num)
    rw [abs_mul,abs_of_nonneg kn]
    calc
      _ ≤ kernel t*(sqrt t*(log t)^2/10) :=
        mul_le_mul_of_nonneg_left (theta_sqrt_log32 rh (ha.trans ht.1)) kn
      _ = ((log t+1)/sqrt t)*(t⁻¹/10) := by
        unfold kernel
        field_simp
        nlinarith only [sq_sqrt tp.le, congrArg (fun z : ℝ => z * log t) (sq_sqrt tp.le)]
      _ ≤ ((21/20:ℝ)*M)*(t⁻¹/10) :=
        mul_le_mul_of_nonneg_right numerator (by positivity)
      _ = _ := by ring
  have inverseCont : ContinuousOn (fun t : ℝ => (21/200:ℝ)*M*t⁻¹) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have tp := ap.trans_le ht.1
    fun_prop (disch := positivity)
  have integral : |∫ t in a..b,kernel t*E t| ≤ (21/200:ℝ)*M*(1/2) := calc
    _ ≤ ∫ t in a..b,|kernel t*E t| := intervalIntegral.abs_integral_le_integral_abs hab
    _ ≤ ∫ t in a..b,(21/200:ℝ)*M*t⁻¹ :=
      intervalIntegral.integral_mono_on hab (JointDusart.kernel_integrable a1 hab).abs
        inverseCont.intervalIntegrable (fun _ ht => atPoint ht)
    _ = (21/200:ℝ)*M*log (b/a) := by
      rw [intervalIntegral.integral_const_mul, integral_inv (Set.notMem_uIcc_of_lt ap bp)]
    _ ≤ _ := mul_le_mul_of_nonneg_left width (by positivity)
  rw [difference a1 hab]
  calc
    _ ≤ |g b*E b-g a*E a|+|∫ t in a..b,kernel t*E t| := abs_add_le _ _
    _ ≤ M/10+M/10+(21/200:ℝ)*M*(1/2) := by
      exact add_le_add ((abs_sub _ _).trans (add_le_add (endpoint hab) (endpoint le_rfl))) integral
    _ ≤ _ := by change _ ≤ 0.26*M; linarith only [mNonneg]

/-- The old two-sided Greaves log-cubic budget is already available on
short intervals starting at or above 2^36. -/
theorem short_reciprocal_cubic (rh : RiemannHypothesis)
    {a b : ℝ} (ha : (2:ℝ)^36 ≤ a) (hab : a ≤ b) (width : log (b/a) ≤ 1/2) :
    |D b-D a| ≤ 0.4/(log a)^3 := by
  have aLog := log_base_lower.trans (log_le_log (by positivity : (0:ℝ) < 2^36) ha)
  have lp : 0 < log a := by linarith only [aLog]
  have ratio := JointDusart.log_pow_div_sqrt (k:=4) (by decide)
    (by positivity : (0:ℝ) < 2^36)
    ((by norm_num : (2:ℝ)*(4:ℕ) ≤ 24).trans log_base_lower) ha
  have base : (log ((2:ℝ)^36))^4/sqrt ((2:ℝ)^36) ≤ (25:ℝ)^4/262144 := by
    rw [show sqrt ((2:ℝ)^36) = 262144 from
      (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)]
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (by linarith only [log_base_lower]) log_base_upper 4) (by norm_num)
  apply (short_reciprocal_schoenfeld rh ((by norm_num : (2:ℝ)^32 ≤ 2^36).trans ha) hab width).trans
  apply (le_div_iff₀ (pow_pos lp 3)).mpr
  rw [show 0.26*(log a/sqrt a)*(log a)^3 = 0.26*((log a)^4/sqrt a) by ring]
  exact (mul_le_mul_of_nonneg_left (ratio.trans base) (by norm_num)).trans (by norm_num)

/-- Above score 143, the published D3 quarter-cell bound follows from
Schoenfeld directly, including the original rounding slack 79. -/
theorem quarter_reciprocal_upper_schoenfeld (rh : RiemannHypothesis) {u : ℕ}
    (hu : 144 ≤ u) :
    (∑ p ∈ DyadicPrimeMass.block u (u+1), 1/(p:ℝ)) ≤
      1/(u:ℝ) - 1/(2*(u:ℝ)^2) + 79/(u:ℝ)^3 := by
  let a := DyadicPrimeMass.boundary u
  let b := DyadicPrimeMass.boundary (u+1)
  let U : ℝ := u
  have hun : (144:ℝ) ≤ U := by dsimp [U]; exact_mod_cast hu
  have up : 0 < U := by linarith
  have bpos (v : ℕ) : 0 < DyadicPrimeMass.boundary v := rpow_pos_of_pos (by norm_num) _
  have hab : a ≤ b := rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ u) (by norm_num))
  have alog : log a = U/4*log 2 := DyadicPrimeMass.boundary_log _
  have blog : log b = (U+1)/4*log 2 := by
    show log (DyadicPrimeMass.boundary (u+1)) = _
    rw [DyadicPrimeMass.boundary_log]
    push_cast
    rfl
  have minlog : (0.1725:ℝ)*U ≤ log a := by
    rw [alog]
    have loglo : (0.69:ℝ) ≤ log 2 := by linarith only [log_two_gt_d9]
    nlinarith only [mul_le_mul_of_nonneg_right loglo up.le]
  have age : (2:ℝ)^36 ≤ a := by
    unfold a DyadicPrimeMass.boundary
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith only [hun]
  have width : log (b/a) ≤ 1/2 := by
    rw [log_div (bpos _).ne' (bpos _).ne', blog, alog]
    linarith only [log_two_lt_d9]
  have error₀ := (abs_le.mp (short_reciprocal_cubic rh age hab width)).2
  have minpos : 0 < 0.1725*U := by positivity
  have lgp := minpos.trans_le minlog
  have lgb := lgp.trans_le (log_le_log (bpos _) hab)
  have error : D b-D a ≤ 78/U^3 := by
    apply error₀.trans
    calc
      _ ≤ 0.4/(0.1725*U)^3 :=
        div_le_div_of_nonneg_left (by norm_num) (pow_pos minpos 3)
          (pow_le_pow_left₀ minpos.le minlog 3)
      _ = (0.4/0.1725^3)/U^3 := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have scaling : log (log b) - log (log a) = log (1+1/U) := by
    rw [← log_div lgb.ne' lgp.ne', blog, alog]
    congr 1
    field_simp [up.ne', (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  have lbound := (DyadicPrimeMass.log_bounds (by positivity : 0 ≤ 1/U)).2
  rw [show (∑ p ∈ DyadicPrimeMass.block u (u+1), 1/(p:ℝ)) =
    Cutpoints.cumulative ⌊b⌋₊ - Cutpoints.cumulative ⌊a⌋₊ from PrimeMass.bin_eq (Nat.floor_mono hab)]
  unfold D at error
  calc
    _ ≤ log (log b)-log (log a)+78/U^3 := by linarith only [error]
    _ ≤ (1/U)-(1/U)^2/2+(1/U)^3/3+78/U^3 := by
      rw [scaling]
      exact add_le_add lbound le_rfl
    _ ≤ _ := by
      change _ ≤ 1/U-1/(2*U^2)+79/U^3
      rw [show 1/U-(1/U)^2/2+(1/U)^3/3+78/U^3 =
        1/U-1/(2*U^2)+(78+1/3)/U^3 by ring]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right (by norm_num) (by positivity))

open private HalfGreaves.loglog_edge from OppermannP2.HalfGreavesMarks

/-- The same reciprocal error as the archived soft-group proof for
Greaves scores 4608 and above. -/
theorem greaves_group_error_schoenfeld (rh : RiemannHypothesis) {a b : ℕ}
    (ha : 4608 ≤ a) (ab : a ≤ b) (width : b ≤ a+64) :
    |Cutpoints.cumulative ⌊Cutpoints.edge b⌋₊ - Cutpoints.cumulative ⌊Cutpoints.edge a⌋₊ -
      (log (b:ℝ)-log (a:ℝ))| ≤ (2/5:ℝ)/(log (Cutpoints.edge a))^3 := by
  let A := Cutpoints.edge a
  let B := Cutpoints.edge b
  have ord : A ≤ B := rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast ab) (by norm_num))
  have base : (2:ℝ)^36 ≤ A := by
    unfold A Cutpoints.edge
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have h : (4608:ℝ) ≤ a := by exact_mod_cast ha
    linarith only [h]
  have pos (c : ℕ) : 0 < Cutpoints.edge c := rpow_pos_of_pos (by norm_num) _
  have short : log (B/A) ≤ 1/2 := by
    have w : (b:ℝ) ≤ (a:ℝ)+64 := by exact_mod_cast width
    have ld : (0:ℝ) ≤ log 2 := by positivity
    have diff : ((b:ℝ)-a)/128 ≤ 1/2 := by linarith only [w]
    have mul := mul_le_mul_of_nonneg_right diff ld
    rw [log_div (pos b).ne' (pos a).ne']
    unfold Cutpoints.edge
    rw [log_rpow (by norm_num), log_rpow (by norm_num)]
    linarith only [mul,log_two_lt_d9]
  have raw := short_reciprocal_cubic rh base ord short
  have pa : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have pb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  dsimp [D,A,B] at raw
  rw [HalfGreaves.loglog_edge pa,HalfGreaves.loglog_edge pb] at raw
  convert raw using 1
  · congr 1
    ring
  · norm_num

open DyadicPrimeMass BlockSieve

/-- The physical-pair ratio at every archived D9 cutoff from score 160
onward, using only the checked Schoenfeld estimate. -/
theorem quarter_product_ratio_schoenfeld (rh : RiemannHypothesis) {Z v : ℕ}
    (large : 160 ≤ Z) (range : Z ≤ v) :
    let a := boundary Z
    let b := boundary v
    (Z:ℝ)/v * (27^4/(27^4+11):ℝ) ≤ Volume.sieveVolume b / Volume.sieveVolume a := by
  dsimp only
  let a := boundary Z
  let b := boundary v
  let ε : ℝ := 11/27^4
  let N : ℕ := 2^40 - 1
  let R := Volume.sievePrimes b \ Volume.sievePrimes a
  have largeR : (160:ℝ) ≤ Z := by exact_mod_cast large
  have zp : (0:ℝ) < Z := by linarith
  have vp : (0:ℝ) < v := zp.trans_le (by exact_mod_cast range)
  have hab : a ≤ b := Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast range) (by norm_num))
  have ha : (2:ℝ)^40 ≤ a := by
    dsimp [a, boundary]
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    linarith
  have a1 : 1 < a := (by norm_num : (1:ℝ) < (2:ℝ)^40).trans_le ha
  have cut : (N:ℝ) < a := (by norm_num [N] : (N:ℝ) < (2:ℝ)^40).trans_le ha
  have mem (p : ℕ) (hp : p ∈ R) : p.Prime ∧ a ≤ (p:ℝ) ∧ (p:ℝ) ≤ b := by
    obtain ⟨pb, pa⟩ := mem_sdiff.mp hp
    have data := Volume.mem_sievePrimes.mp pb
    exact ⟨data.1, le_of_not_gt (fun hlt => pa (Volume.mem_sievePrimes.mpr ⟨data.1,hlt⟩)), data.2.le⟩
  have baseLog : (24:ℝ) ≤ log ((2:ℝ)^40) := by
    rw [log_pow]
    norm_num
    linarith only [log_two_gt_d9]
  have baseSqrt : sqrt ((2:ℝ)^40) = 2^20 :=
    (sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  have baseTop : log ((2:ℝ)^40) ≤ 28 := by
    rw [log_pow]
    norm_num
    linarith only [log_two_lt_d9]
  have mono := JointDusart.log_pow_div_sqrt (k:=1) (by decide)
    (by positivity : (0:ℝ) < (2:ℝ)^40)
    ((by norm_num : (2:ℝ)*(1:ℕ) ≤ 24).trans baseLog) ha
  simp only [pow_one, baseSqrt] at mono
  have raw := (abs_le.mp (reciprocal_schoenfeld rh
    ((by norm_num : (2:ℝ)^36 ≤ 2^40).trans ha) hab)).2
  have err : D b-D a ≤ 0.43*28/2^20 := calc
    _ ≤ 0.43*(log a/sqrt a) := raw
    _ ≤ 0.43*(log ((2:ℝ)^40)/(2:ℝ)^20) :=
      mul_le_mul_of_nonneg_left mono (by norm_num)
    _ ≤ _ := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right baseTop (by norm_num))
        (by norm_num)
  have budget : 0.43*28/2^20 + 2*(N:ℝ)⁻¹ ≤ log (1+ε) :=
    (by norm_num [ε, N] : _ ≤ 2*ε/(ε+2)).trans
      (Real.le_log_one_add_of_nonneg (by norm_num [ε]))
  have ratio := ExplicitPrimeEstimates.product_ratio_of_difference R a1 hab
    (by decide +kernel) cut mem (by norm_num [ε]) err budget
  have logarithm : log b / log a = (v:ℝ) / Z := by
    rw [show log b = (v:ℝ)/4*log 2 from boundary_log _,
        show log a = (Z:ℝ)/4*log 2 from boundary_log _]
    field_simp [zp.ne', (log_pos (by norm_num : (1:ℝ) < 2)).ne']
  let U := (1+ε)*((v:ℝ)/Z)
  have inv : (V R)⁻¹ ≤ U := ratio.trans_eq (by dsimp [U]; rw [← logarithm]; ring)
  have vr : 0 < V R := V_pos (fun p hp => (mem p hp).1)
  have sub : Volume.sievePrimes a ⊆ Volume.sievePrimes b := by
    intro p hp
    obtain ⟨hprime, hlt⟩ := Volume.mem_sievePrimes.mp hp
    exact Volume.mem_sievePrimes.mpr ⟨hprime, hlt.trans_le hab⟩
  have union : Volume.sievePrimes a ∪ R = Volume.sievePrimes b :=
    union_sdiff_self_eq_union.trans (union_eq_right.mpr sub)
  have prod_split : Volume.sieveVolume b = Volume.sieveVolume a * V R := by
    unfold Volume.sieveVolume
    rw [← union]
    exact prod_union disjoint_sdiff
  change _ ≤ Volume.sieveVolume b / Volume.sieveVolume a
  rw [show Volume.sieveVolume b / Volume.sieveVolume a = V R by
    rw [prod_split]
    field_simp [(Volume.sieveVolume_pos a).ne']]
  have upos : 0 < U := by dsimp [U, ε]; positivity
  refine le_of_mul_le_mul_right ?_ upos
  have exact_recip : ((Z:ℝ)/v*(27^4/(27^4+11):ℝ))*U = 1 := by
    dsimp [U, ε]
    field_simp [zp.ne', vp.ne']
  rw [exact_recip, mul_comm]
  simpa only [inv_mul_cancel₀ vr.ne'] using mul_le_mul_of_nonneg_right inv vr.le


#print axioms theta_sqrt_log32
#print axioms theta_sqrt_log36
#print axioms reciprocal_schoenfeld
#print axioms short_reciprocal_schoenfeld
#print axioms short_reciprocal_cubic
#print axioms quarter_reciprocal_upper_schoenfeld
#print axioms greaves_group_error_schoenfeld
#print axioms quarter_product_ratio_schoenfeld

end

end OppermannP2.SchoenfeldUpstream
