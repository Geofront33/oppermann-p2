import OppermannP2.Analytic.SchoenfeldPsiIntegral
import OppermannP2.Analytic.SchoenfeldGreavesInitial
import SchoenfeldRH.LargeRH

/-! The initial Greaves rows from the integrated Chebyshev error. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev MeasureTheory LegendreP2 DusartReduction Cutpoints ExplicitPrimeEstimates
open ButheTransfer (psiBand_sparse_33554432)
open scoped Topology
open private JointDusart.log_pow_div_sqrt JointDusart.ratio_at_25 from OppermannP2.Analytic.JointDusart
open private ButheTransfer.le_root_of_pow_le from OppermannP2.Analytic.ButheTransfer
open private ButheTransfer.den ButheTransfer.psi_step ButheTransfer.base from
  OppermannP2.Analytic.ButhePsiDirect
open private HalfGreaves.base_edge HalfGreaves.loglog_edge from OppermannP2.HalfGreavesMarks

noncomputable section

private abbrev A : ℝ := 4194304
private abbrev T : ℝ := 33554432

private theorem logA : 15.24 ≤ log A ∧ log A ≤ 15.25 := by
  rw [show A = (2:ℝ)^22 by norm_num, log_pow]
  norm_num only [Nat.cast_ofNat]
  exact ⟨by linarith only [log_two_gt_d9], by linarith only [log_two_lt_d9]⟩

private theorem logT : 17.328 ≤ log T ∧ log T ≤ 17.329 := by
  rw [show T = (2:ℝ)^25 by norm_num, log_pow]
  norm_num only [Nat.cast_ofNat]
  exact ⟨by linarith only [log_two_gt_d9], by linarith only [log_two_lt_d9]⟩

private theorem sqrtA : sqrt A = 2048 := by
  rw [show A = (2048:ℝ)^2 by norm_num, sqrt_sq (by norm_num)]

private theorem sqrtT : 5792 ≤ sqrt T :=
  le_sqrt_of_sq_le (by norm_num)

private theorem not_power : ¬ IsPrimePow (4194305 : ℕ) := by
  intro hp
  obtain ⟨p,k,pr,kp,eq⟩ := (isPrimePow_nat_iff _).mp hp
  have prime5 : Nat.Prime 5 := by decide
  have d : 5 ∣ p := prime5.dvd_of_dvd_pow (by rw [eq]; decide)
  have p5 : 5 = p := (Nat.prime_dvd_prime_iff_eq prime5 pr).mp d
  subst p
  rcases eq_or_lt_of_le (show 1 ≤ k by omega) with one | more
  · rw [← one] at eq
    norm_num at eq
  · have dv : 25 ∣ (4194305 : ℕ) := by
      rw [← eq, show (25:ℕ)=5^2 by decide]
      exact pow_dvd_pow _ (by omega)
    exact (by decide : ¬ (25 ∣ (4194305 : ℕ))) dv

private theorem psi_seed : 4194440 ≤ psi A := by
  have start := ButheTransfer.bitmapPsiStage22Verified.1.1
  have point : ButheTransfer.bitmapPsiStage22State =
      ⟨4194305,171804292203244990739,171804303992248693802⟩ := by decide +kernel
  rw [point] at start
  change (171804292203244990739 : ℝ)/40960000000000 ≤ psi (4194305:ℝ) at start
  have step := ButheTransfer.psi_step 4194304
  change psi (4194305:ℝ) = psi A + log (ButheTransfer.base 4194305) at step
  rw [ButheTransfer.base, ite_eq_right not_power] at step
  norm_num at step
  linarith only [step,start]

private theorem psi_le_short {y : ℝ} (lo : 100 ≤ y) (hi : y ≤ T) :
    psi y ≤ y + 0.81*sqrt y := by
  linarith only [(abs_le.mp (psiBand_sparse_33554432 y lo hi)).1]

private theorem root_at_most {x m : ℝ} {d : ℕ} (xp : 0 ≤ x) (mp : 0 ≤ m)
    (dp : d ≠ 0) (h : x ≤ m^d) : x^((d:ℝ)⁻¹) ≤ m := by
  calc
    _ ≤ (m^d)^((d:ℝ)⁻¹) := rpow_le_rpow xp h (by positivity)
    _ = _ := by
      rw [← rpow_natCast, ← rpow_mul mp, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr dp), rpow_one]

private theorem anchor_theta : 4192060 ≤ theta A := by
  let u := A^(3:ℝ)⁻¹
  let v := A^(5:ℝ)⁻¹
  have lower : 100 ≤ u := ButheTransfer.le_root_of_pow_le (d:=3) (by norm_num) (by decide)
    (by norm_num)
  have upper : u ≤ 162 := root_at_most (d:=3) (by norm_num) (by norm_num) (by decide)
    (by norm_num)
  have upv : v ≤ 22 := root_at_most (d:=5) (by norm_num) (by norm_num) (by decide)
    (by norm_num)
  have du : sqrt u ≤ 13 := (sqrt_le_sqrt upper).trans (sqrt_le_iff.mpr (by norm_num))
  have ds : sqrt (2048:ℝ) ≤ 46 := (sqrt_le_iff.mpr (by norm_num))
  have p2 : psi (2048:ℝ) ≤ 2086 := by
    linarith only [psi_le_short (by norm_num : (100:ℝ) ≤ 2048)
      (by norm_num : (2048:ℝ) ≤ T), ds]
  have p3 : psi u ≤ 173 := by
    linarith only [psi_le_short lower (upper.trans (by norm_num)), du, upper]
  have vp : 0 ≤ v := by unfold v; positivity
  have const : log 4+4 ≤ 5.4 := by
    rw [show (4:ℝ)=2^2 by norm_num, log_pow]
    linarith only [log_two_lt_d9]
  have p5 : psi v ≤ 119 := by
    have cv := mul_le_mul_of_nonneg_right const vp
    linarith only [psi_le_const_mul_self vp, cv, upv]
  have split := psi_sub_theta_le_psi_add_psi_add_psi A
  change psi A-theta A ≤ psi (A^(2:ℝ)⁻¹)+psi u+psi v at split
  rw [show (2:ℝ)⁻¹=1/2 by norm_num, ← sqrt_eq_rpow, sqrtA] at split
  linarith only [split,psi_seed,p2,p3,p5]

private theorem psi_large_upper (rh : RiemannHypothesis) {x : ℝ} (hx : T ≤ x) :
    |psi x-x| ≤ 0.04*sqrt x*(log x)^2 := by
  have prime := (SchoenfeldRH.schoenfeld_large_of_RH rh x
    ((by norm_num : (30000:ℝ) ≤ T).trans hx)).le
  refine prime.trans ?_
  calc
    _ ≤ (sqrt x*(log x)^2)/25 := div_le_div_of_nonneg_left (by positivity)
      (by norm_num) (by linarith only [pi_gt_d2])
    _ = _ := by ring

private theorem theta_power_lower (rh : RiemannHypothesis) {x : ℝ} (hx : A ≤ x) :
    0.98*sqrt x ≤ psi x-theta x := by
  have xp : 0 ≤ x := (by norm_num : (0:ℝ) ≤ A).trans hx
  let y := sqrt x
  have lo : 2048 ≤ y := by rw [← sqrtA]; exact sqrt_le_sqrt hx
  have yp : 0 < y := by linarith only [lo]
  have s : psi y ≥ 0.98*y := by
    rcases le_or_gt y T with early | late
    · have b := (abs_le.mp (psiBand_sparse_33554432 y (by linarith only [lo]) early)).2
      have gr : 41 ≤ sqrt y := le_sqrt_of_sq_le (by linarith only [lo])
      have mul := mul_le_mul_of_nonneg_right gr (sqrt_nonneg y)
      rw [← pow_two, sq_sqrt yp.le] at mul
      linarith only [b,mul,sqrt_nonneg y]
    · have fact := (JointDusart.log_pow_div_sqrt (k:=2) (by decide)
        (by positivity : 0 < JointDusart.lowerHeight)
        ((by norm_num : (2:ℝ)*(2:ℕ) ≤ 17).trans JointDusart.lowerHeight_log)
        (show JointDusart.lowerHeight ≤ y by norm_num [JointDusart.lowerHeight] at *; exact late.le)).trans
        JointDusart.ratio_at_25
      have b := (abs_le.mp (psi_large_upper rh late.le)).1
      have q := (div_le_iff₀ (sqrt_pos.mpr yp)).mp fact
      have mul := mul_le_mul_of_nonneg_right q (sqrt_nonneg y)
      rw [show 0.052*sqrt y*sqrt y=0.052*y by
        rw [mul_assoc,←pow_two,sq_sqrt yp.le]] at mul
      linarith only [b,mul,yp]
  have split := psi_sub_theta_ge_psi_add_psi_add_psi xp
  rw [show (2:ℝ)⁻¹=1/2 by norm_num, ← sqrt_eq_rpow] at split
  exact (show 0.98*sqrt x ≤ psi (sqrt x) from s).trans
    (by linarith only [split,psi_nonneg (x^(3:ℝ)⁻¹),psi_nonneg (x^(7:ℝ)⁻¹)])

private def kernelDer (t : ℝ) :=
  -(2*(log t)^2+3*log t+2)/(t^3*(log t)^3)

private theorem kernel_derivative {t : ℝ} (ht : 1 < t) :
    HasDerivAt kernel (kernelDer t) t := by
  have tp : 0 < t := by linarith
  have lp := log_pos ht
  have den := ((hasDerivAt_pow 2 t).mul ((Real.hasDerivAt_log tp.ne').pow 2))
  have nz : t^2*(log t)^2 ≠ 0 := ne_of_gt (by positivity)
  refine ((Real.hasDerivAt_log tp.ne').const_add 1 |>.div den nz).congr_deriv ?_
  unfold kernelDer
  norm_num
  field_simp [tp.ne',lp.ne']
  ring

private def endpoint (t : ℝ) := (0.04*log t-0.98/log t)/sqrt t

private theorem endpoint_derivative {t : ℝ} (ht : 1 < t) :
    HasDerivAt endpoint
      ((0.04+0.98/(log t)^2-(0.04*log t-0.98/log t)/2)/(t*sqrt t)) t := by
  have tp : 0 < t := by linarith
  have lp := log_pos ht
  have sp := sqrt_pos.mpr tp
  have hd := ((Real.hasDerivAt_log tp.ne').const_mul 0.04).sub
    ((hasDerivAt_const t (0.98:ℝ)).div (Real.hasDerivAt_log tp.ne') lp.ne')
  refine (hd.div (Real.hasDerivAt_sqrt tp.ne') sp.ne').congr_deriv ?_
  have ss := sq_sqrt tp.le
  simp only [Pi.sub_apply, Pi.div_apply]
  field_simp [tp.ne',lp.ne',sp.ne']
  generalize sqrt t = s at ss ⊢
  rw [← ss]
  ring

private theorem endpoint_decreases : AntitoneOn endpoint (Set.Ici T) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici _)
  · intro t ht
    exact (endpoint_derivative (by linarith only [show T ≤ t from ht])).continuousAt.continuousWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    exact (endpoint_derivative (by linarith only [show T < t from ht])).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Ici] at ht
    have H : 1 < t := by linarith only [show T < t from ht]
    have L := logT.1.trans (log_le_log (by positivity : 0 < T) ht.le)
    have lp := log_pos H
    rw [(endpoint_derivative H).deriv]
    apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
    have reciprocal : (log t)⁻¹ ≤ 1/17 := by
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 17)
        (by linarith only [L])
    have square := pow_le_pow_left₀ (inv_nonneg.mpr lp.le) reciprocal 2
    rw [inv_pow] at square
    simp only [div_eq_mul_inv]
    norm_num at square
    linarith only [reciprocal,square,L]

private theorem endpoint_upper (rh : RiemannHypothesis) {b : ℝ} (hb : T ≤ b) :
    g b*E b ≤ endpoint b := by
  have ap : 1 < b := by linarith only [hb]
  have bp : 0 < b := by linarith only [ap]
  have lp := log_pos ap
  have bound : E b ≤ 0.04*sqrt b*(log b)^2 - 0.98*sqrt b := by
    have bs := (abs_le.mp (psi_large_upper rh hb)).2
    have sep := theta_power_lower rh ((by norm_num : A ≤ T).trans hb)
    unfold E
    linarith only [bs,sep]
  have hh := mul_le_mul_of_nonneg_left bound (show 0 ≤ g b by unfold g; positivity)
  have rewrite : g b*(0.04*sqrt b*(log b)^2-0.98*sqrt b) = endpoint b := by
    have sp := sqrt_pos.mpr bp
    have ss := sq_sqrt bp.le
    unfold g endpoint
    field_simp [bp.ne',lp.ne',sp.ne']
    nlinarith only [ss]
  rwa [rewrite] at hh

private theorem endpoint_neg_upper (rh : RiemannHypothesis) {a c : ℝ} (ha : T ≤ a)
    (pp : psi a - theta a ≤ c*sqrt a) :
    -(g a*E a) ≤ (0.04*log a+c/log a)/sqrt a := by
  have a1 : 1 < a := (by norm_num : 1 < T).trans_le ha
  have ap : 0<a := by linarith
  have lp := log_pos a1
  have sp := sqrt_pos.mpr ap
  have w := (abs_le.mp (psi_large_upper rh ha)).1
  have inner : -E a ≤ 0.04*sqrt a*(log a)^2+c*sqrt a := by
    unfold E
    linarith only [pp,w]
  have x := mul_le_mul_of_nonneg_left inner (show 0 ≤ g a by unfold g; positivity)
  have hh : g a*(0.04*sqrt a*(log a)^2+c*sqrt a) = (0.04*log a+c/log a)/sqrt a := by
    have ss := sq_sqrt ap.le
    unfold g
    field_simp [ap.ne',lp.ne',sp.ne']
    generalize sqrt a = s at ss ⊢
    rw [← ss]
  rwa [← neg_mul_eq_mul_neg,hh] at x

private theorem right_budget (rh : RiemannHypothesis) {b : ℝ} (hb : T ≤ b) :
    g b*E b ≤ 0.000110 := by
  refine (endpoint_upper rh hb).trans ((endpoint_decreases (Set.mem_Ici.mpr le_rfl : T ∈ Set.Ici T) (Set.mem_Ici.mpr hb) hb).trans ?_)
  have p := (show (0:ℝ) < 17.329 by norm_num)
  have q := (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.98)
    (log_pos (by norm_num : 1 < T)) logT.2)
  unfold endpoint
  apply (div_le_iff₀ (by positivity : 0 < sqrt T)).mpr
  linarith only [q,logT.2,sqrtT]

private theorem left_budget : -(g A*E A) ≤ 0.0000352 := by
  have logp : 0 < log A := by linarith only [logA.1]
  unfold g E
  rw [show -((A*log A)⁻¹*(theta A-A)) = (A-theta A)/(A*log A) by
    rw [div_eq_mul_inv]
    ring]
  apply (div_le_iff₀ (by positivity : 0 < A*log A)).mpr
  norm_num at *
  linarith only [anchor_theta,logA.1]

private theorem boundary_budget : 0.11*kernel A*A*sqrt A ≤ 0.0000038 := by
  rw [sqrtA, show (0.11:ℝ)*kernel A*A*2048 = 0.11*(1+log A)/(2048*(log A)^2) by
    unfold kernel
    field_simp [(log_pos (by norm_num : 1 < A)).ne']
    norm_num]
  have sq := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤15.24) logA.1 2
  apply (div_le_iff₀ (by positivity : 0 < (2048:ℝ)*(log A)^2)).mpr
  nlinarith only [sq,logA.2]

private def areaPrimitive (t : ℝ) := 2/(sqrt t*log t)

private def areaDensity (t : ℝ) := (log t+2)/(t*sqrt t*(log t)^2)

private theorem area_derivative {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun t => -areaPrimitive t) (areaDensity t) t := by
  have tp : 0 < t := by linarith
  have lp := log_pos ht
  have sp := sqrt_pos.mpr tp
  have hd := (Real.hasDerivAt_sqrt tp.ne').mul (Real.hasDerivAt_log tp.ne')
  have nz : sqrt t*log t ≠ 0 := ne_of_gt (by positivity)
  refine (((hasDerivAt_const t (2:ℝ)).div hd nz).neg).congr_deriv ?_
  unfold areaDensity
  have ss := sq_sqrt tp.le
  simp only [Pi.mul_apply]
  field_simp [tp.ne',sp.ne',lp.ne']
  generalize sqrt t = s at ss ⊢
  rw [← ss]
  ring

private theorem kernel_continuous {a b : ℝ} (base : 1 < a) (order : a ≤ b) :
    ContinuousOn kernel (Set.uIcc a b) := by
  rw [Set.uIcc_of_le order]
  intro t ht
  exact (kernel_derivative (base.trans_le ht.1)).continuousAt.continuousWithinAt

private theorem area_lower {b : ℝ} (hb : T ≤ b) :
    0.0000414 ≤ ∫ t in A..b, kernel t*sqrt t := by
  have ab : A ≤ b := (by norm_num : A ≤ T).trans hb
  have co := (kernel_continuous (by norm_num : 1 < A) ab).mul continuous_sqrt.continuousOn
  have coT := (kernel_continuous (by norm_num : 1 < A) (by norm_num : A ≤ T)).mul
    continuous_sqrt.continuousOn
  have coR : ContinuousOn areaDensity (Set.uIcc A T) := by
    rw [Set.uIcc_of_le (by norm_num : A ≤ T)]
    intro t ht
    have tp : 1 < t := (by norm_num : 1 < A).trans_le ht.1
    have tp' : 0 < t := by linarith
    have lp := log_pos tp
    unfold areaDensity
    fun_prop (disch := positivity)
  have area := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun t => -areaPrimitive t) (f':=areaDensity) (a:=A) (b:=T)
    (fun t ht => by
      rw [Set.uIcc_of_le (by norm_num : A ≤ T)] at ht
      exact area_derivative ((by norm_num : 1 < A).trans_le ht.1)) coR.intervalIntegrable
  have scale : (∫ t in A..T, 0.94*areaDensity t) ≤ ∫ t in A..T, kernel t*sqrt t := by
    apply intervalIntegral.integral_mono_on (by norm_num) (coR.intervalIntegrable.const_mul 0.94)
      coT.intervalIntegrable
    intro t ht
    have tp : 1<t := (by norm_num : 1 < A).trans_le ht.1
    have tp' : 0<t := by linarith
    have lp := log_pos tp
    have sp := sqrt_pos.mpr tp'
    have ss := sq_sqrt tp'.le
    have L := logA.1.trans (log_le_log (by norm_num) ht.1)
    change 0.94 * areaDensity t ≤ kernel t * sqrt t
    rw [show kernel t*sqrt t = (1+log t)/(t*sqrt t*(log t)^2) by
      unfold kernel
      field_simp [tp'.ne',lp.ne',sp.ne']
      nlinarith only [ss]]
    unfold areaDensity
    rw [← mul_div_assoc, div_le_div_iff_of_pos_right (by positivity)]
    linarith only [L]
  rw [intervalIntegral.integral_const_mul,area] at scale
  have move := intervalIntegral.integral_mono_interval
    (f:=fun t => kernel t*sqrt t) (a:=A) (b:=T) (c:=A) (d:=b)
    le_rfl (by norm_num) hb
    (by
      filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc A b) measurableSet_Ioc] with t ht
      have lt := log_pos ((by norm_num : 1 < A).trans ht.1)
      have tp : 0 < t := (by norm_num : 0 < A).trans ht.1
      unfold kernel
      positivity) co.intervalIntegrable
  have pA : 2/(2048*(15.25:ℝ)) ≤ areaPrimitive A := by
    unfold areaPrimitive
    rw [sqrtA]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith only [logA.1])
      (by linarith only [logA.2])
  have pT : areaPrimitive T ≤ 2/(5792*(17.328:ℝ)) := by
    unfold areaPrimitive
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul sqrtT logT.1 (by norm_num) (sqrt_nonneg T))
  linarith only [scale,move,pA,pT]

private theorem weighted_kernel (rh : RiemannHypothesis) {a b : ℝ} (aa : A ≤ a) (ab : a ≤ b) :
    (∫ t in a..b, kernel t*E t) ≤ 0.11*kernel a*a*sqrt a-
      (0.98-0.0825)*(∫ t in a..b, kernel t*sqrt t) := by
  have a1 : 1 < a := (by norm_num : 1 < A).trans_le aa
  have kco := kernel_continuous a1 ab
  have aux {t : ℝ} (ht : t ∈ Set.uIcc a b) : 1 < t := by
    rw [Set.uIcc_of_le ab] at ht
    exact a1.trans_le ht.1
  have co : ContinuousOn kernelDer (Set.uIcc a b) := by
    intro t ht
    have tp : 0 < t := by linarith only [aux ht]
    have lp := log_pos (aux ht)
    unfold kernelDer
    fun_prop (disch := positivity)
  have w := SchoenfeldPsiIntegral.weighted_error_upper (K:=kernel) (K':=kernelDer)
    rh aa ab (fun _ ht => kernel_derivative (aux ht))
    (fun t ht => by
      have lp := log_pos (aux ht)
      have tp : 0 < t := by linarith only [aux ht]
      exact ⟨by unfold kernel; positivity, by
        unfold kernelDer
        exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)⟩)
    co.intervalIntegrable
  have i1 := (SchoenfeldPsiIntegral.error_integrable a b).continuousOn_mul kco
  have i2 : IntervalIntegrable (fun t => 0.98*(kernel t*sqrt t)) volume a b :=
    ((kco.mul continuous_sqrt.continuousOn).intervalIntegrable).const_mul (0.98:ℝ)
  have comp := intervalIntegral.integral_mono_on ab (JointDusart.kernel_integrable a1 ab)
    (i1.sub i2) (fun t ht => by
      have s := theta_power_lower rh (aa.trans ht.1)
      have t1 : 1 < t := a1.trans_le ht.1
      have lp := log_pos t1
      have kp : 0 ≤ kernel t := by unfold kernel; positivity
      change kernel t * E t ≤ kernel t*(psi t-t)-0.98*(kernel t*sqrt t)
      unfold E
      nlinarith only [mul_le_mul_of_nonneg_left s kp])
  rw [intervalIntegral.integral_sub i1 i2,intervalIntegral.integral_const_mul] at comp
  linarith only [w,comp]

private theorem kernel_budget (rh : RiemannHypothesis) {b : ℝ} (hb : T ≤ b) :
    (∫ t in A..b, kernel t*E t) ≤ 0.0000038-(0.98-0.0825)*0.0000414 := by
  have ab : A ≤ b := (by norm_num : A ≤ T).trans hb
  linarith only [weighted_kernel rh (a:=A) le_rfl ab,boundary_budget,area_lower hb]


/-- The directed reciprocal error needed by the initial half-square rows. -/
theorem greaves_reciprocal_no_finite_psi (rh : RiemannHypothesis) {b : ℝ} (ab : A ≤ b) :
    D b-D A ≤ 400000/(69*22)^3 := by
  rcases le_or_gt b T with early | late
  · have direct := root_difference_upper_of_local (by norm_num : 1<A) ab
      (k:=15) (s:=2048) (by norm_num) (by linarith only [logA.1]) (by norm_num) sqrtA.ge
      (fun t ht => by
        have band := SparsePsiEarly.theta_both (by linarith only [ht.1]) (ht.2.trans early)
        unfold E
        exact ⟨by linarith only [band.1], by linarith only [band.2,sqrt_nonneg t]⟩)
    linarith only [direct]
  · have d := difference (by norm_num : 1<A) ab
    have r := right_budget rh late.le
    have e := kernel_budget rh late.le
    linarith only [d,r,e,left_budget]

theorem greaves_mark_prefix_error_without_finite_psi (k : ℕ) :
    cumulative ⌊edge (2816+k : ℕ)⌋₊ - cumulative ⌊edge (2816 : ℕ)⌋₊ -
      (log (2816+k : ℕ) - log (2816 : ℕ)) ≤ 400000/(69*22)^3 := by
  let a := edge (2816:ℕ)
  let b := edge (2816+k:ℕ)
  have e0 : a=A := HalfGreaves.base_edge.trans (by norm_num)
  have ord : a≤b := by
    unfold a b edge
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right 2816 k) (by norm_num)
  rw [e0] at ord
  have estimate := greaves_reciprocal_no_finite_psi TailPrimeInputsRH.rh ord
  rw [← e0] at estimate
  dsimp only [D,a,b] at estimate
  rw [HalfGreaves.loglog_edge (by positivity),HalfGreaves.loglog_edge (by norm_num)] at estimate
  linarith only [estimate]

#print axioms greaves_reciprocal_no_finite_psi
#print axioms greaves_mark_prefix_error_without_finite_psi

end

end OppermannP2.SchoenfeldUpstream

namespace OppermannP2.HalfGreaves

/-- The first sixteen exact-group rows, with the analytic input discharged. -/
theorem initial_bridge_verified {n : ℕ} (lower : 2^39-1≤n) (upper : n≤2^55-1) :
    HoldsAt n :=
  initial_bridge_of_prefix SchoenfeldUpstream.greaves_mark_prefix_error_without_finite_psi lower upper

#print axioms initial_bridge_verified

end OppermannP2.HalfGreaves
