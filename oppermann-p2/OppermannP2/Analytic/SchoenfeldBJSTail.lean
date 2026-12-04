import OppermannP2.Analytic.SchoenfeldGreavesNoPsi
import OppermannP2.Analytic.SchoenfeldCompact
import OppermannP2.Analytic.CompactThetaCertificate.Stage0141

/-! Directed reciprocal estimates above the finite BJS sieve. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev MeasureTheory LegendreP2 DusartReduction Finset
open private endpoint endpoint_decreases endpoint_upper theta_power_lower psi_large_upper
    weighted_kernel from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private JointDusart.log_pow_div_sqrt from OppermannP2.Analytic.JointDusart
open private JointDusart.psi_sub_theta_uniform from OppermannP2.Analytic.JointDusartTail

noncomputable section

private abbrev C : ℝ := (2:ℝ)^28
private abbrev G : ℝ := (2:ℝ)^32

private theorem logC : 19.407 ≤ log C ∧ log C ≤ 19.409 := by
  rw [show C = (2:ℝ)^28 from rfl, log_pow]
  norm_num only [Nat.cast_ofNat]
  exact ⟨by linarith only [log_two_gt_d9], by linarith only [log_two_lt_d9]⟩

private theorem logG : 22.18 ≤ log G ∧ log G ≤ 22.19 := by
  rw [show G = (2:ℝ)^32 from rfl, log_pow]
  norm_num only [Nat.cast_ofNat]
  exact ⟨by linarith only [log_two_gt_d9], by linarith only [log_two_lt_d9]⟩

private theorem sqrtC : sqrt C = 16384 := by
  rw [show C = (16384:ℝ)^2 by norm_num, sqrt_sq (by norm_num)]

private theorem sqrtG : sqrt G = 65536 := by
  rw [show G = (65536:ℝ)^2 by norm_num, sqrt_sq (by norm_num)]

private theorem left_le (rh : RiemannHypothesis) {a c : ℝ} (ha : C ≤ a)
    (pp : psi a - theta a ≤ c*sqrt a) :
    -(g a*E a) ≤ (0.04*log a+c/log a)/sqrt a := by
  have a1 : 1 < a := (by norm_num : 1 < C).trans_le ha
  have ap : 0<a := by linarith
  have lp := log_pos a1
  have sp := sqrt_pos.mpr ap
  have w := (abs_le.mp (psi_large_upper rh ((by norm_num : (33554432:ℝ) ≤ C).trans ha))).1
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

private theorem area_nonneg {a b : ℝ} (ha : 1 < a) (ord : a ≤ b) :
    0 ≤ ∫ t in a..b, kernel t*sqrt t := by
  apply intervalIntegral.integral_nonneg ord
  intro t ht
  have lp := log_pos (ha.trans_le ht.1)
  unfold kernel
  positivity

private theorem kernel_le (rh : RiemannHypothesis) {a b : ℝ} (ha : C ≤ a) (ab : a ≤ b) :
    (∫ t in a..b, kernel t*E t) ≤ 0.11*(1+log a)/(sqrt a*(log a)^2) := by
  have h := weighted_kernel rh ((by norm_num : (4194304:ℝ) ≤ C).trans ha) ab
  have a1 : 1 < a := (by norm_num : 1 < C).trans_le ha
  have ap : 0 < a := by linarith
  have lp := log_pos a1
  have sp := sqrt_pos.mpr ap
  have form : 0.11*kernel a*a*sqrt a = 0.11*(1+log a)/(sqrt a*(log a)^2) := by
    have ss := sq_sqrt ap.le
    unfold kernel
    field_simp [ap.ne',lp.ne',sp.ne']
    generalize sqrt a = s at ss ⊢
    rw [← ss]
  rw [form] at h
  linarith only [h,area_nonneg a1 ab]

private theorem tail_sum (rh : RiemannHypothesis) {a b c : ℝ} (aC : C ≤ a) (ab : a ≤ b)
    (pp : psi a-theta a ≤ c*sqrt a) :
    D b-D a ≤ 0.08*(log a/sqrt a) + (c-0.98+0.11)/(sqrt a*log a) +
      0.11/(sqrt a*(log a)^2) := by
  have a1 : 1 < a := (by norm_num : 1 < C).trans_le aC
  have ap : 0 < a := by linarith
  have lp := log_pos a1
  have sp := sqrt_pos.mpr ap
  have aT : (33554432:ℝ) ≤ a := (by norm_num : (33554432:ℝ) ≤ C).trans aC
  have right := (endpoint_upper rh (aT.trans ab)).trans
    (endpoint_decreases (Set.mem_Ici.mpr aT) (Set.mem_Ici.mpr (aT.trans ab)) ab)
  have dd := difference a1 ab
  have recalc : (0.04*log a+c/log a)/sqrt a + endpoint a +
      0.11*(1+log a)/(sqrt a*(log a)^2) =
      0.08*(log a/sqrt a) + (c-0.98+0.11)/(sqrt a*log a) + 0.11/(sqrt a*(log a)^2) := by
    unfold endpoint
    field_simp [lp.ne',sp.ne']
    ring
  rw [← recalc]
  linarith only [dd,left_le rh aC pp,right,kernel_le rh aC ab]

private theorem elementary_tail_numeric {a f ell u s c : ℝ} (fa : f ≤ a) (fp : 0 < f)
    (ellp : 0 < ell) (L : ell ≤ log f) (U : log f ≤ u) (early : 2 ≤ log f)
    (sp : 0 < s) (fs : s ≤ sqrt f) (cp : 0 ≤ c) :
    0.08*(log a/sqrt a) + c/(sqrt a*log a) + 0.11/(sqrt a*(log a)^2) ≤
      0.08*(u/s) + c/(s*ell) + 0.11/(s*ell^2) := by
  have lp : ell ≤ log a := L.trans (log_le_log fp fa)
  have sr : s ≤ sqrt a := fs.trans (sqrt_le_sqrt fa)
  have w : log a/sqrt a ≤ u/s := by
    have z := JointDusart.log_pow_div_sqrt (k:=1) (by decide) fp
      (by norm_num; exact early) fa
    rw [pow_one,pow_one] at z
    exact z.trans (div_le_div₀ (ellp.le.trans (L.trans U)) U sp fs)
  have qb : c/(sqrt a*log a) ≤ c/(s*ell) :=
    div_le_div_of_nonneg_left cp (by positivity) (mul_le_mul sr lp ellp.le (sqrt_nonneg _))
  have qc : (0.11:ℝ)/(sqrt a*(log a)^2) ≤ 0.11/(s*ell^2) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul sr (pow_le_pow_left₀ ellp.le lp 2) (by positivity) (sqrt_nonneg _))
  linarith only [w,qb,qc]

/-- A uniform signed reciprocal bound beyond the compact BJS certificate. -/
theorem bjs_reciprocal_above_compact (rh : RiemannHypothesis) {a b : ℝ}
    (ha : (2:ℝ)^28 ≤ a) (ab : a ≤ b) : D b-D a ≤ 0.0000985 := by
  rcases le_or_gt a G with near | far
  · have D := tail_sum rh ha ab (psi_sub_theta_compact ha near)
    have est := elementary_tail_numeric (f:=C) (c:=1.13) ha (by norm_num)
      (by norm_num) logC.1 logC.2 ((by norm_num : (2:ℝ)≤19.407).trans logC.1)
      (by norm_num) sqrtC.ge (by norm_num)
    norm_num at *
    linarith only [D,est]
  · have raw := (abs_le.mp (JointDusart.psi_sub_theta_uniform
        ((by norm_num : (1:ℝ) ≤ G).trans far.le))).2
    have D := tail_sum rh ha ab raw
    have est := elementary_tail_numeric (f:=G) (c:=15.33) far.le (by norm_num)
      (by norm_num) logG.1 logG.2 ((by norm_num : (2:ℝ)≤22.18).trans logG.1)
      (by norm_num) sqrtG.ge (by norm_num)
    norm_num at *
    linarith only [D,est]

private theorem theta_C_lower : 268380000 ≤ theta C := by
  let n : ℕ := 268435456
  let m : ℕ := 268437139
  have low := CompactThetaCount.compact0141_3_valid.1.1
  have endpoint : 268413660 ≤ theta (m : ℝ) := by
    exact (show (268413660:ℝ) ≤
      (CompactThetaCount.compact0141_3.low:ℝ)/ExplicitChebyshevButhe.logDen by
      norm_num [CompactThetaCount.compact0141_3,ExplicitChebyshevButhe.logDen]).trans
      (show _ ≤ theta (m : ℝ) from low)
  have logm : log (m : ℝ) ≤ 20 := by
    have z := log_le_log (by norm_num [m] : (0:ℝ) < m) (by norm_num [m] : (m:ℝ) ≤ 2^28+2^20)
    have zz := log_le_log (by norm_num : (0:ℝ) < 2^28+2^20)
      (by norm_num : (2:ℝ)^28+2^20≤(2:ℝ)^28*(257/256))
    have zzz : log ((2:ℝ)^28*(257/256)) ≤ 20 := by
      rw [log_mul (by positivity) (by norm_num),log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_two_lt_d9,log_le_sub_one_of_pos (by norm_num : (0:ℝ)<257/256)]
    exact z.trans (zz.trans zzz)
  have ni : n ≤ m := by decide
  have h := CompactThetaCount.theta_increase ni
  have hcard : (CompactThetaCount.blockPrimes n m).card ≤ 1683 := by
    exact (Finset.card_filter_le _ _).trans_eq (by norm_num [n,m,Nat.card_Ioc])
  have diff : theta (m : ℝ)-theta (n : ℝ) ≤ 33660 := calc
    _ = _ := h
    _ ≤ ∑ p ∈ CompactThetaCount.blockPrimes n m, (20:ℝ) := by
      apply sum_le_sum
      intro p hp
      obtain ⟨p1,p2⟩ := mem_Ioc.mp (mem_filter.mp hp).1
      apply (log_le_log _ (by exact_mod_cast p2)).trans logm
      exact_mod_cast (by omega : 0 < p)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      have d : ((CompactThetaCount.blockPrimes n m).card:ℝ) ≤ 1683 := by exact_mod_cast hcard
      linarith only [d]
  rw [show C = (n:ℝ) by norm_num [C,n]]
  linarith only [diff,endpoint]

/-- The splice value at the fixed end of the finite BJS interval. -/
theorem bjs_reciprocal_from_compact_anchor (rh : RiemannHypothesis) {b : ℝ}
    (hb : (2:ℝ)^28 ≤ b) : D b-D ((2:ℝ)^28) ≤ 0.000056 := by
  have cp : 1 < C := by norm_num
  have gp : 0 < C*log C := by have := log_pos cp; positivity
  have left : -(g C*E C) ≤ 0.0000107 := by
    unfold g E
    rw [show -((C*log C)⁻¹*(theta C-C)) = (C-theta C)/(C*log C) by
      rw [div_eq_mul_inv]; ring]
    apply (div_le_iff₀ gp).mpr
    have th := theta_C_lower
    have ll := logC.1
    norm_num [C] at th ll ⊢
    linarith only [th,ll]
  have ct : (33554432:ℝ) ≤ C := by norm_num
  have right : g b*E b ≤ 0.0000444 := by
    apply (endpoint_upper rh (ct.trans hb)).trans
    apply (endpoint_decreases (Set.mem_Ici.mpr ct) (Set.mem_Ici.mpr (ct.trans hb)) hb).trans
    unfold endpoint
    rw [sqrtC]
    have inv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.98) (log_pos cp) logC.2
    apply (div_le_iff₀ (by norm_num : (0:ℝ) < 16384)).mpr
    linarith only [inv,logC.2]
  have integral : (∫ t in C..b, kernel t*E t) ≤ 0.0000004 := by
    apply (kernel_le rh (a:=C) le_rfl hb).trans
    rw [sqrtC]
    have pow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 19.407) logC.1 2
    have lg := log_pos cp
    apply (div_le_iff₀ (by positivity : 0 < (16384:ℝ)*(log C)^2)).mpr
    linarith only [pow,logC.2]
  change D b-D C ≤ _
  rw [difference (a:=C) (b:=b) cp hb]
  linarith only [left,right,integral]

#print axioms bjs_reciprocal_above_compact
#print axioms bjs_reciprocal_from_compact_anchor

end

end OppermannP2.SchoenfeldUpstream
