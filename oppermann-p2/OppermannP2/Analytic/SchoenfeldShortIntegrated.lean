import OppermannP2.Analytic.SchoenfeldGreavesNoPsi

/-! A local two-sided reciprocal-prime estimate from the integrated Chebyshev error. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev MeasureTheory LegendreP2 DusartReduction
open private psi_large_upper endpoint endpoint_upper endpoint_neg_upper endpoint_decreases
  kernelDer kernel_derivative kernel_continuous from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private JointDusart.log_pow_div_sqrt JointDusart.ratio_at_25 from OppermannP2.Analytic.JointDusart
open private ButheTransfer.le_root_of_pow_le from OppermannP2.Analytic.ButheTransfer

noncomputable section

private abbrev C : ℝ := (2:ℝ)^25

private theorem psi_linear_upper (rh : RiemannHypothesis) {x : ℝ} (hx : 100 ≤ x) :
    psi x ≤ 1.1*x := by
  have xp : 0 < x := by linarith
  rcases le_or_gt x (33554432:ℝ) with early | late
  · have a := (abs_le.mp (ButheTransfer.psiBand_sparse_33554432 x hx early)).1
    have s := le_sqrt_of_sq_le (show (10:ℝ)^2 ≤ x by linarith)
    have z := mul_le_mul_of_nonneg_right s (sqrt_nonneg x)
    rw [← pow_two, sq_sqrt xp.le] at z
    linarith only [z,a,sqrt_nonneg x]
  · have a := (abs_le.mp (psi_large_upper rh late.le)).2
    have ratio :=
      (JointDusart.log_pow_div_sqrt (k:=2) (by decide)
        (by positivity : 0 < JointDusart.lowerHeight)
        ((by norm_num : (2:ℝ)*(2:ℕ) ≤ 17).trans JointDusart.lowerHeight_log)
        (show JointDusart.lowerHeight ≤ x by norm_num [JointDusart.lowerHeight]; exact late.le)).trans
        JointDusart.ratio_at_25
    have coeff := (div_le_iff₀ (sqrt_pos.mpr xp)).mp ratio
    have mm := mul_le_mul_of_nonneg_right coeff (sqrt_nonneg x)
    rw [show 0.052*sqrt x*sqrt x=0.052*x by rw [mul_assoc,←pow_two,sq_sqrt xp.le]] at mm
    linarith only [a,mm,xp]

private theorem coarse_psi_upper {x : ℝ} (xp : 0 ≤ x) : psi x ≤ 5.4*x := by
  have coeff : log 4+4 ≤ 5.4 := by
    rw [show (4:ℝ)=2^2 by norm_num,log_pow]
    linarith only [log_two_lt_d9]
  exact (psi_le_const_mul_self xp).trans (mul_le_mul_of_nonneg_right coeff xp)

theorem prime_power_cap (rh : RiemannHypothesis) {x : ℝ} (hx : (2:ℝ)^25 ≤ x) :
    psi x-theta x ≤ 2*sqrt x := by
  have xp := (by positivity : (0:ℝ) < C).trans_le hx
  let u := x^(3:ℝ)⁻¹
  let v := x^(5:ℝ)⁻¹
  have up : 0 ≤ u := by unfold u; positivity
  have vp : 0 ≤ v := by unfold v; positivity
  have s : 100 ≤ sqrt x := le_sqrt_of_sq_le ((by norm_num : (100:ℝ)^2 ≤ C).trans hx)
  have sixth : (16:ℝ) ≤ x^(6:ℝ)⁻¹ := ButheTransfer.le_root_of_pow_le (d:=6)
    (by norm_num) (by decide) ((by norm_num : (16:ℝ)^6 ≤ C).trans hx)
  have uBound : 16*u ≤ sqrt x := calc
    _ ≤ x^(6:ℝ)⁻¹*u := mul_le_mul_of_nonneg_right sixth up
    _ = _ := by
      unfold u
      rw [← rpow_add xp,sqrt_eq_rpow]
      congr 1
      norm_num
  have tenth : (128:ℝ) ≤ x^(3/10:ℝ) := by
    have low : (128:ℝ)^10 ≤ x^3 := (by norm_num : (128:ℝ)^10 ≤ C^3).trans
      (pow_le_pow_left₀ (by positivity) hx 3)
    have cap := ButheTransfer.le_root_of_pow_le (d:=10) (by norm_num : (0:ℝ) ≤ 128)
      (by decide) low
    rw [← rpow_natCast,← rpow_mul xp.le] at cap
    norm_num at cap
    exact cap
  have vBound : 128*v ≤ sqrt x := calc
    _ ≤ x^(3/10:ℝ)*v := mul_le_mul_of_nonneg_right tenth vp
    _ = _ := by
      unfold v
      rw [← rpow_add xp,sqrt_eq_rpow]
      congr 1
      norm_num
  have pp := psi_sub_theta_le_psi_add_psi_add_psi x
  change psi x-theta x ≤ psi (x^(2:ℝ)⁻¹)+psi u+psi v at pp
  rw [show (2:ℝ)⁻¹=1/2 by norm_num,←sqrt_eq_rpow] at pp
  linarith only [pp,psi_linear_upper rh s,coarse_psi_upper up,coarse_psi_upper vp,
    uBound,vBound,sqrt_nonneg x]

private theorem right_lower_cap_decreases {a b : ℝ} (ha : C ≤ a) (ab : a ≤ b) :
    (0.04*log b+2/log b)/sqrt b ≤ (0.04*log a+2/log a)/sqrt a := by
  have a1 : 1 < a := (by norm_num : 1 < C).trans_le ha
  have ap : 0 < a := by linarith
  have lp := log_pos a1
  have low := JointDusart.lowerHeight_log.trans (log_le_log (by positivity : 0 < C) ha)
  have M := JointDusart.log_pow_div_sqrt (k:=1) (by decide) ap
    ((by norm_num : (2:ℝ)*(1:ℕ) ≤ 17).trans low) ab
  simp only [pow_one] at M
  have inv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (show 0 < sqrt a*log a by positivity)
    (mul_le_mul (sqrt_le_sqrt ab) (log_le_log ap ab) lp.le (sqrt_nonneg b))
  have split {x : ℝ} (xp : 0 < x) (lz : log x ≠ 0) :
      (0.04*log x+2/log x)/sqrt x = 0.04*(log x/sqrt x)+2/(sqrt x*log x) := by
    field_simp [lz,(sqrt_pos.mpr xp).ne']
  rw [split ap lp.ne',split (ap.trans_le ab) (log_pos (a1.trans_le ab)).ne']
  linarith only [M,inv]

private theorem signed_endpoints (rh : RiemannHypothesis) {a b : ℝ} (ha : C ≤ a) (ab : a ≤ b) :
    |g b*E b-g a*E a| ≤ 0.08*(log a/sqrt a)+1.02/(sqrt a*log a) := by
  have a1 : 1 < a := (by norm_num : 1 < C).trans_le ha
  have ap : 0 < a := by linarith
  have lp := log_pos a1
  have atc : (33554432:ℝ) ≤ a := (by norm_num : (33554432:ℝ) ≤ C).trans ha
  have right := (endpoint_upper rh (atc.trans ab)).trans
    (endpoint_decreases (Set.mem_Ici.mpr atc) (Set.mem_Ici.mpr (atc.trans ab)) ab)
  have left := endpoint_neg_upper rh atc (prime_power_cap rh ha)
  have rightneg := (endpoint_neg_upper rh (atc.trans ab) (prime_power_cap rh (ha.trans ab))).trans
    (right_lower_cap_decreases ha ab)
  have leftpos := endpoint_upper rh atc
  have eq : endpoint a + (0.04*log a+2/log a)/sqrt a =
      0.08*(log a/sqrt a)+1.02/(sqrt a*log a) := by
    unfold endpoint
    field_simp [lp.ne',(sqrt_pos.mpr ap).ne']
    ring
  rw [← eq, abs_le]
  exact ⟨by linarith only [rightneg,leftpos],by linarith only [right,left]⟩

private def radiusDensity (t : ℝ) := (1+log t)/(sqrt t*(log t)^2)

private theorem radius_antitone {a b : ℝ} (ha : 1 < a) (ab : a ≤ b) :
    radiusDensity b ≤ radiusDensity a := by
  have ap : 0 < a := by linarith
  have lp := log_pos ha
  have sl := sqrt_le_sqrt ab
  have ll := log_le_log ap ab
  have bt := one_div_le_one_div_of_le (show 0 < sqrt a*log a by positivity)
    (mul_le_mul sl ll lp.le (sqrt_nonneg b))
  have bu := one_div_le_one_div_of_le (show 0 < sqrt a*(log a)^2 by positivity)
    (mul_le_mul sl (pow_le_pow_left₀ lp.le ll 2) (by positivity) (sqrt_nonneg b))
  have eq {t : ℝ} (tp : 1 < t) :
      radiusDensity t = 1/(sqrt t*log t)+1/(sqrt t*(log t)^2) := by
    have t0 : 0 < t := by linarith
    unfold radiusDensity
    field_simp [(sqrt_pos.mpr t0).ne',(log_pos tp).ne']
    ring
  rw [eq ha,eq (ha.trans_le ab)]
  exact add_le_add bt bu

private theorem area_cap {a b : ℝ} (ha : 1 < a) (ab : a ≤ b)
    (short : log b-log a ≤ 1/2) :
    (∫ t in a..b,kernel t*sqrt t) ≤ 0.5*radiusDensity a := by
  have ap : 0 < a := by linarith
  have uc {t : ℝ} (ht : t ∈ Set.uIcc a b) : 0 < t := by
    rw [Set.uIcc_of_le ab] at ht
    exact ap.trans_le ht.1
  have invCon : ContinuousOn (fun t => t⁻¹) (Set.uIcc a b) := by
    intro t ht
    exact continuousAt_inv₀ (uc ht).ne' |>.continuousWithinAt
  have invInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=log) (a:=a) (b:=b) (fun _ h => Real.hasDerivAt_log (uc h).ne')
      invCon.intervalIntegrable
  have bound : (∫ t in a..b,kernel t*sqrt t) ≤ ∫ t in a..b, radiusDensity a*t⁻¹ := by
    apply intervalIntegral.integral_mono_on ab
      ((kernel_continuous ha ab).mul continuous_sqrt.continuousOn).intervalIntegrable
      (invCon.intervalIntegrable.const_mul _)
    intro t ht
    have tp := ap.trans_le ht.1
    have lp := log_pos (ha.trans_le ht.1)
    have sp := sqrt_pos.mpr tp
    have eq : kernel t*sqrt t=radiusDensity t*t⁻¹ := by
      have ss := sq_sqrt tp.le
      unfold radiusDensity kernel
      field_simp [tp.ne',lp.ne',sp.ne']
      generalize sqrt t = s at ss ⊢
      rw [←ss]
    change kernel t*sqrt t ≤ _
    rw [eq]
    exact mul_le_mul_of_nonneg_right (radius_antitone ha ht.1) (by positivity)
  rw [intervalIntegral.integral_const_mul,invInt] at bound
  refine bound.trans ?_
  have ln := log_pos ha
  have rd : 0 ≤ radiusDensity a := by unfold radiusDensity; positivity
  linarith only [mul_le_mul_of_nonneg_left short rd]

private theorem integrated_theta_abs (rh : RiemannHypothesis) {a b : ℝ} (ha : C ≤ a) (ab : a ≤ b) :
    |∫ t in a..b, kernel t*E t| ≤ 0.11*radiusDensity a +
      2.0825*(∫ t in a..b,kernel t*sqrt t) := by
  have a1 : 1 < a := (by norm_num : 1 < C).trans_le ha
  have ap : 0 < a := by linarith
  have kc := kernel_continuous a1 ab
  have kder : ∀ t ∈ Set.uIcc a b, 1 < t := by
    rw [Set.uIcc_of_le ab]
    intro t ht
    exact a1.trans_le ht.1
  have kSign : ∀ t ∈ Set.uIcc a b, 0 ≤ kernel t ∧ kernelDer t ≤ 0 := by
    intro t ht
    have t0 : 0 < t := by linarith only [kder t ht]
    have lp := log_pos (kder t ht)
    refine ⟨by unfold kernel; positivity, ?_⟩
    unfold kernelDer
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity)
  have dc : ContinuousOn kernelDer (Set.uIcc a b) := by
    intro t ht
    have tp : 0 < t := by linarith only [kder t ht]
    have lp := log_pos (kder t ht)
    unfold kernelDer
    fun_prop (disch := positivity)
  have absψ := SchoenfeldPsiIntegral.weighted_error_abs rh
    ((by norm_num : (4194304:ℝ) ≤ C).trans ha) ab (fun _ h => kernel_derivative (kder _ h))
    kSign dc.intervalIntegrable
  have rform : 0.11*kernel a*a*sqrt a=0.11*radiusDensity a := by
    have lp := log_pos a1
    have ss := sq_sqrt ap.le
    unfold kernel radiusDensity
    field_simp [ap.ne',lp.ne',(sqrt_pos.mpr ap).ne']
    generalize sqrt a = s at ss ⊢
    rw [←ss]
  rw [rform] at absψ
  have psiI := (SchoenfeldPsiIntegral.error_integrable a b).continuousOn_mul kc
  have powI : IntervalIntegrable (fun t => kernel t*(psi t-theta t)) volume a b :=
    ((psi_mono.intervalIntegrable (a:=a) (b:=b)).sub
      (theta_mono.intervalIntegrable (a:=a) (b:=b))).continuousOn_mul kc
  have sInt : IntervalIntegrable (fun t => 2*(kernel t*sqrt t)) volume a b :=
    ((kc.mul continuous_sqrt.continuousOn).intervalIntegrable).const_mul 2
  have thetaI : (∫ t in a..b, kernel t*E t) =
      (∫ t in a..b, kernel t*(psi t-t)) - ∫ t in a..b, kernel t*(psi t-theta t) := by
    rw [← intervalIntegral.integral_sub psiI powI]
    apply intervalIntegral.integral_congr
    intro t _
    unfold E
    ring
  have powNonneg : 0 ≤ ∫ t in a..b, kernel t*(psi t-theta t) := by
    apply intervalIntegral.integral_nonneg ab
    intro t ht
    have sign := (kSign t ((Set.uIcc_of_le ab).symm ▸ ht)).1
    exact mul_nonneg sign (sub_nonneg.mpr (theta_le_psi t))
  have powUpper : (∫ t in a..b, kernel t*(psi t-theta t)) ≤
      2*(∫ t in a..b, kernel t*sqrt t) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on ab powI sInt
    intro t ht
    have sign := (kSign t ((Set.uIcc_of_le ab).symm ▸ ht)).1
    have pp := mul_le_mul_of_nonneg_left (prime_power_cap rh (ha.trans ht.1)) sign
    linarith only [pp]
  rw [thetaI]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg powNonneg]
  linarith only [absψ,powUpper]

/-- A precise, two-sided Schoenfeld price for one quarter-dyadic prime packet. -/
theorem short_reciprocal_integrated (rh : RiemannHypothesis) {a b : ℝ}
    (ha : (2:ℝ)^25 ≤ a) (ab : a ≤ b) (short : log b-log a ≤ 1/2) :
    |D b-D a| ≤ 0.09*(log a/sqrt a) := by
  have a1 : 1 < a := (by norm_num : 1 < C).trans_le ha
  have ap : 0 < a := by linarith
  have lp := log_pos a1
  have sp := sqrt_pos.mpr ap
  rw [difference a1 ab]
  refine (abs_add_le _ _).trans ?_
  have e := signed_endpoints rh ha ab
  have z := integrated_theta_abs rh ha ab
  have area := area_cap a1 ab short
  have lower : (17:ℝ) ≤ log a := JointDusart.lowerHeight_log.trans
    (log_le_log (by positivity : 0 < C) ha)
  have sum : 0.08*(log a/sqrt a)+1.02/(sqrt a*log a)+
      (0.11+2.0825*0.5)*radiusDensity a ≤ 0.09*(log a/sqrt a) := by
    unfold radiusDensity
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17) lower 2
    have r := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 17) lower 3
    have mul := mul_nonneg (sub_nonneg.mpr q) (sub_nonneg.mpr lower)
    generalize log a=l at lp lower q r mul ⊢
    generalize sqrt a=s at sp ⊢
    field_simp [sp.ne',lp.ne']
    nlinarith only [lower,q,r,mul]
  linarith only [e,z,area,sum]

#print axioms prime_power_cap
#print axioms short_reciprocal_integrated

end

end OppermannP2.SchoenfeldUpstream
