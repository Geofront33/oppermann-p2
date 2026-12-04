import OppermannP2.Analytic.SchoenfeldGreavesMixedGroups
import OppermannP2.Analytic.SchoenfeldThetaAnchor29
import OppermannP2.Analytic.ReciprocalCertificate.T131072G4.Complete268435456
import OppermannP2.Analytic.SchoenfeldGreavesBlock3584
import OppermannP2.Analytic.SchoenfeldGreavesBlock3904
import LegendreP2.JointRefinedGroups

/-! Four mixed reciprocal cells from two finite Chebyshev anchors. -/

namespace OppermannP2.SchoenfeldUpstream

open Real MeasureTheory LegendreP2 DusartReduction Cutpoints Chebyshev
open private endpoint endpoint_upper from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private left_le from OppermannP2.Analytic.SchoenfeldBJSTail
open private radiusDensity area_cap integrated_theta_abs
  from OppermannP2.Analytic.SchoenfeldShortIntegrated
open private ButheTransfer.le_root_of_pow_le from OppermannP2.Analytic.ButheTransfer
open private HalfGreaves.loglog_edge from OppermannP2.HalfGreavesMarks

private def Signed (x l u : ℝ) : Prop := -(l:ℝ) ≤ g x*E x ∧ g x*E x ≤ u

private theorem signed_of_anchor {x logLo rootLo l u : ℝ} (one : 1<x) (anchor : ThetaAnchor x)
    (logPos : 0<logLo) (rootPos : 0<rootLo) (logWord : logLo ≤ log x) (rootWord : rootLo ≤ sqrt x)
    (lower : 3/(rootLo*logLo) ≤ l) (upper : 1/(rootLo*logLo) ≤ u) : Signed x l u := by
  have xp : 0<x := zero_lt_one.trans one
  have sp := sqrt_pos.mpr xp
  have lp := log_pos one
  have gp : 0 ≤ g x := by unfold g; positivity
  have scale : g x*sqrt x = 1/(sqrt x*log x) := by
    unfold g
    field_simp [xp.ne',lp.ne',sp.ne']
    nlinarith only [sq_sqrt xp.le]
  have left := mul_le_mul_of_nonneg_left anchor.1 gp
  have right := mul_le_mul_of_nonneg_left anchor.2 gp
  have compare : sqrt x*log x ≥ rootLo*logLo := mul_le_mul rootWord logWord logPos.le sp.le
  have first := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 3)
    (mul_pos rootPos logPos) compare
  have second := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1)
    (mul_pos rootPos logPos) compare
  have shift : g x*(-3*sqrt x)=-(3/(sqrt x*log x)) := by
    calc
      _ = -3*(g x*sqrt x) := by ring
      _ = -3*(1/(sqrt x*log x)) := by rw [scale]
      _ = _ := by ring
  rw [shift] at left
  rw [scale] at right
  exact ⟨(neg_le_neg (first.trans lower)).trans left, right.trans (second.trans upper)⟩

private theorem signed_of_rh {x L U R l u : ℝ} (large : (2:ℝ)^28 ≤ x)
    (logPos : 0<L) (rootPos : 0<R) (logLo : L ≤ log x) (logHi : log x ≤ U) (rootWord : R ≤ sqrt x)
    (budget : (0.04*U+2/L)/R ≤ l) (positiveBudget : (0.04*U-0.98/U)/R ≤ u)
    (positiveNumerator : 0 ≤ 0.04*U-0.98/U) : Signed x l u := by
  let rh := TailPrimeInputsRH.rh
  have enough : (2:ℝ)^25 ≤ x := (by norm_num : (2:ℝ)^25 ≤ 2^28).trans large
  have explicit : (33554432:ℝ) ≤ x := by norm_num at enough ⊢; exact enough
  have lp := logPos.trans_le logLo
  have sp := rootPos.trans_le rootWord
  have plus := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2) logPos logLo
  have minus := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 0.98) lp logHi
  have neg := left_le rh large (prime_power_cap rh enough)
  have pos := endpoint_upper rh explicit
  unfold endpoint at pos
  have hL : (0.04*log x+2/log x)/sqrt x ≤ l :=
    ((div_le_div_of_nonneg_right (by linarith only [logHi,plus]) sp.le).trans
      (div_le_div_of_nonneg_left (by have := lp.trans_le logHi; positivity) rootPos rootWord)).trans budget
  have hU : (0.04*log x-0.98/log x)/sqrt x ≤ u :=
    ((div_le_div_of_nonneg_right (by linarith only [logHi,minus]) sp.le).trans
      (div_le_div_of_nonneg_left positiveNumerator rootPos rootWord)).trans positiveBudget
  exact ⟨neg_le.mp (neg.trans hL), pos.trans hU⟩

private theorem sqrt_edge {score exp root : ℕ} (scoreWord : score=64*exp)
    (power : (root:ℝ)^4 ≤ (2:ℝ)^exp) : (root:ℝ) ≤ sqrt (edge score) := by
  rw [edge,sqrt_eq_rpow,←rpow_mul (by norm_num : (0:ℝ) ≤ 2)]
  have h := ButheTransfer.le_root_of_pow_le (d:=4) (by positivity : 0 ≤ (root:ℝ)) (by decide) power
  rw [←rpow_natCast,←rpow_mul (by norm_num : (0:ℝ) ≤ 2)] at h
  convert h using 2
  rw [scoreWord]
  push_cast
  ring

private theorem edge_early {score : ℕ} (enough : 3584 ≤ score) : (2:ℝ)^28 ≤ edge score := by
  rw [edge,←rpow_natCast]
  have h : (3584:ℝ) ≤ score := by exact_mod_cast enough
  apply rpow_le_rpow_of_exponent_le (by norm_num)
  norm_num only [Nat.cast_ofNat]
  linarith only [h]

private theorem edge_mono' {s t : ℕ} (order : s ≤ t) : edge s ≤ edge t :=
  rpow_le_rpow_of_exponent_le (by norm_num) (div_le_div_of_nonneg_right (by exact_mod_cast order) (by norm_num))

private theorem log_edge' (s : ℕ) : log (edge s)=(s:ℝ)/128*log 2 := log_rpow (by norm_num) _

private theorem quartile {a b : ℕ} {L U R lA uA lB uB intCap allow : ℝ}
    (aLarge : 3584 ≤ a) (bPos : 0<b) (ab : a ≤ b) (short : b ≤ a+64)
    (logL : L ≤ log (edge a)) (logU : log (edge a) ≤ U) (rootWord : R ≤ sqrt (edge a))
    (logPos : 0<L) (rootPos : 0<R)
    (sA : Signed (edge a) lA uA) (sB : Signed (edge b) lB uB)
    (budget : (0.11+2.0825*0.5)*(1+U)/(R*L^2) ≤ intCap)
    (allowed : allow ≤ (2/5:ℝ)/U^3)
    (upper : uB+lA+intCap ≤ allow) (lower : uA+lB+intCap ≤ allow) : MixedReciprocalError a b := by
  have ea := edge_early aLarge
  have order := edge_mono' ab
  have a1 := (by norm_num : (1:ℝ)<2^28).trans_le ea
  have earlier := (by norm_num : (2:ℝ)^25 ≤ 2^28).trans ea
  have delta : log (edge b)-log (edge a) ≤ 1/2 := by
    rw [log_edge',log_edge',←sub_mul]
    have len : (b:ℝ) ≤ (a:ℝ)+64 := by exact_mod_cast short
    have num : (b:ℝ)/128-(a:ℝ)/128 ≤ 1/2 := by linarith only [len]
    have h := mul_le_mul_of_nonneg_right num (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith only [h,log_two_lt_d9]
  have radi : radiusDensity (edge a) ≤ (1+U)/(R*L^2) := by
    unfold radiusDensity
    have log1 := logPos.trans_le logL
    have sqrt1 := rootPos.trans_le rootWord
    exact (div_le_div_of_nonneg_right (by linarith only [logU]) (by positivity)).trans
      (div_le_div_of_nonneg_left (by have := log1.trans_le logU; positivity)
        (by positivity) (mul_le_mul rootWord (pow_le_pow_left₀ logPos.le logL 2) (by positivity) sqrt1.le))
  have small := integrated_theta_abs TailPrimeInputsRH.rh earlier order
  have area := area_cap a1 order delta
  have ib : |∫ t in edge a..edge b,kernel t*E t| ≤ intCap := by
    have scaled := mul_le_mul_of_nonneg_left radi (by norm_num : (0:ℝ) ≤ 0.11+2.0825*0.5)
    have scaled' : (0.11+2.0825*0.5)*radiusDensity (edge a) ≤ (0.11+2.0825*0.5)*(1+U)/(R*L^2) := by
      simpa only [mul_div_assoc] using scaled
    linarith only [small,area,scaled',budget]
  have al : allow ≤ (2/5:ℝ)/(log (edge a))^3 := allowed.trans
    (div_le_div_of_nonneg_left (by norm_num) (by have := logPos.trans_le logL; positivity)
      (pow_le_pow_left₀ (logPos.trans_le logL).le logU 3))
  have estimation : |D (edge b)-D (edge a)| ≤ (2/5:ℝ)/(log (edge a))^3 := by
    rw [difference a1 order,abs_le]
    obtain ⟨lo,hi⟩ := abs_le.mp ib
    exact ⟨by linarith only [lo,sA.2,sB.1,lower,al], by linarith only [hi,sA.1,sB.2,upper,al]⟩
  have apos : (0:ℝ)<(a:ℕ) := by exact_mod_cast (by omega : 0<a)
  have bpos : (0:ℝ)<(b:ℕ) := by exact_mod_cast bPos
  dsimp only [D] at estimation
  rw [HalfGreaves.loglog_edge apos,HalfGreaves.loglog_edge bpos] at estimation
  unfold MixedReciprocalError
  convert estimation using 2
  ring

private theorem log3648 : (19.75:ℝ) ≤ log (edge (3648:ℕ)) ∧
    log (edge (3648:ℕ)) ≤ 19.76 := by
  rw [log_edge']
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

private theorem root3648 : (19483:ℝ) ≤ sqrt (edge (3648:ℕ)) :=
  sqrt_edge (exp:=57) (root:=19483) (by decide) (by norm_num)

private theorem signed3648 : Signed (edge (3648:ℕ)) (45767/1000000000) (38024/1000000000) :=
  signed_of_rh (edge_early (by decide)) (by norm_num) (by norm_num)
    log3648.1 log3648.2 root3648 (by norm_num) (by norm_num) (by norm_num)

private theorem log3712 : (20.10:ℝ) ≤ log (edge (3712:ℕ)) ∧
    log (edge (3712:ℕ)) ≤ 20.11 := by
  rw [log_edge']
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

private theorem root3712 : (23170:ℝ) ≤ sqrt (edge (3712:ℕ)) :=
  sqrt_edge (exp:=58) (root:=23170) (by decide) (by norm_num)

private theorem edge3712 : edge (3712:ℕ)=(2:ℝ)^29 := by
  norm_num [edge,←rpow_natCast]

private theorem signed3712 (h : ThetaAnchor ((2:ℝ)^29)) :
    Signed (edge (3712:ℕ)) (6442/1000000000) (2148/1000000000) := by
  have witness : ThetaAnchor (edge (3712:ℕ)) := by rwa [edge3712]
  exact signed_of_anchor ((by norm_num : (1:ℝ)<2^28).trans_le (edge_early (by decide))) witness
    (by norm_num) (by norm_num) log3712.1 root3712 (by norm_num) (by norm_num)

private theorem log3776 : (20.44:ℝ) ≤ log (edge (3776:ℕ)) ∧
    log (edge (3776:ℕ)) ≤ 20.45 := by
  rw [log_edge']
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

private theorem root3776 : (27554:ℝ) ≤ sqrt (edge (3776:ℕ)) :=
  sqrt_edge (exp:=59) (root:=27554) (by decide) (by norm_num)

private theorem signed3776 : Signed (edge (3776:ℕ)) (33239/1000000000) (27948/1000000000) :=
  signed_of_rh (edge_early (by decide)) (by norm_num) (by norm_num)
    log3776.1 log3776.2 root3776 (by norm_num) (by norm_num) (by norm_num)

private theorem log3840 : (20.79:ℝ) ≤ log (edge (3840:ℕ)) ∧
    log (edge (3840:ℕ)) ≤ 20.80 := by
  rw [log_edge']
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

private theorem root3840 : (32768:ℝ) ≤ sqrt (edge (3840:ℕ)) :=
  sqrt_edge (exp:=60) (root:=32768) (by decide) (by norm_num)

private theorem edge3840 : edge (3840:ℕ)=(2:ℝ)^30 := by
  norm_num [edge,←rpow_natCast]

private theorem signed3840 (h : ThetaAnchor ((2:ℝ)^30)) :
    Signed (edge (3840:ℕ)) (4404/1000000000) (1468/1000000000) := by
  have witness : ThetaAnchor (edge (3840:ℕ)) := by rwa [edge3840]
  exact signed_of_anchor ((by norm_num : (1:ℝ)<2^28).trans_le (edge_early (by decide))) witness
    (by norm_num) (by norm_num) log3840.1 root3840 (by norm_num) (by norm_num)

private theorem log3904 : (21.14:ℝ) ≤ log (edge (3904:ℕ)) ∧
    log (edge (3904:ℕ)) ≤ 21.15 := by
  rw [log_edge']
  norm_num only [Nat.cast_ofNat]
  constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]

private theorem root3904 : (38967:ℝ) ≤ sqrt (edge (3904:ℕ)) :=
  sqrt_edge (exp:=61) (root:=38967) (by decide) (by norm_num)

private theorem signed3904 : Signed (edge (3904:ℕ)) (24139/1000000000) (20522/1000000000) :=
  signed_of_rh (edge_early (by decide)) (by norm_num) (by norm_num)
    log3904.1 log3904.2 root3904 (by norm_num) (by norm_num) (by norm_num)

theorem mixed_first_pair_of_anchor (at29 : ThetaAnchor ((2:ℝ)^29)) :
    MixedReciprocalError 3648 3712 ∧ MixedReciprocalError 3712 3776 := by
  refine ⟨?_,?_⟩
  · exact quartile (intCap:=3145/1000000000) (allow:=51844/1000000000)
      (by decide) (by decide) (by decide) (by decide) log3648.1 log3648.2 root3648
      (by norm_num) (by norm_num) signed3648 (signed3712 at29)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact quartile (intCap:=2597/1000000000) (allow:=49183/1000000000)
      (by decide) (by decide) (by decide) (by decide) log3712.1 log3712.2 root3712
      (by norm_num) (by norm_num) (signed3712 at29) signed3776
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem mixed_last_pair_of_anchor (at30 : ThetaAnchor ((2:ℝ)^30)) :
    MixedReciprocalError 3776 3840 ∧ MixedReciprocalError 3840 3904 := by
  refine ⟨?_,?_⟩
  · exact quartile (intCap:=2146/1000000000) (allow:=46771/1000000000)
      (by decide) (by decide) (by decide) (by decide) log3776.1 log3776.2 root3776
      (by norm_num) (by norm_num) signed3776 (signed3840 at30)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact quartile (intCap:=1773/1000000000) (allow:=44449/1000000000)
      (by decide) (by decide) (by decide) (by decide) log3840.1 log3840.2 root3840
      (by norm_num) (by norm_num) (signed3840 at30) signed3904
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)


theorem mixed_four_of_theta_anchors (at29 : ThetaAnchor ((2:ℝ)^29)) (at30 : ThetaAnchor ((2:ℝ)^30)) :
    MixedReciprocalError 3648 3712 ∧ MixedReciprocalError 3712 3776 ∧
    MixedReciprocalError 3776 3840 ∧ MixedReciprocalError 3840 3904 := by
  obtain ⟨first, second⟩ := mixed_first_pair_of_anchor at29
  obtain ⟨third, last⟩ := mixed_last_pair_of_anchor at30
  exact ⟨first,second,third,last⟩

theorem compact_mixed_through3584 {a b : ℕ} (first : 3200 ≤ a) (order : a ≤ b) (last : b ≤ 3584) :
    MixedReciprocalError a b := by
  have low : edge (3200:ℕ)=(2:ℝ)^25 := by norm_num [edge,←rpow_natCast]
  have high : edge (3584:ℕ)=(268435456:ℝ) := by norm_num [edge,show (3584:ℝ)/128=(28:ℕ) by norm_num,rpow_natCast]
  have lower : (2:ℝ)^25 ≤ edge a := by rw [←low]; exact edge_mono' first
  have upper : edge b ≤ 268435456 := by rw [←high]; exact edge_mono' last
  have ab := edge_mono' order
  have h := ButheTransfer.ReciprocalBins.reciprocalAbsoluteLate lower (ab.trans upper) (lower.trans ab) upper
  have pos : 1<edge a := (by norm_num : (1:ℝ)<2^25).trans_le lower
  have logU : log (edge a) ≤ 19.41 := by
    have j := log_le_log (zero_lt_one.trans pos) (ab.trans upper)
    rw [show (268435456:ℝ)=2^28 by norm_num,log_pow] at j
    norm_num only [Nat.cast_ofNat] at j
    linarith only [j,log_two_lt_d9]
  have money : (0.00005:ℝ) ≤ (2/5:ℝ)/(log (edge a))^3 :=
    (by norm_num : (0.00005:ℝ) ≤ (2/5:ℝ)/(19.41:ℝ)^3).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos (log_pos pos) 3)
        (pow_le_pow_left₀ (log_pos pos).le logU 3))
  replace h := h.trans money
  have apos : (0:ℝ)<(a:ℕ) := by exact_mod_cast (by omega : 0<a)
  have bpos : (0:ℝ)<(b:ℕ) := by exact_mod_cast (by omega : 0<b)
  dsimp only [D] at h
  rw [HalfGreaves.loglog_edge apos,HalfGreaves.loglog_edge bpos] at h
  unfold MixedReciprocalError
  convert h using 2
  ring

open LegendreP2.Joint.Packed.Refined (level)

private theorem score_from320 {i : ℕ} (h : 320 ≤ i) : level i=3328+64*(i-320) := by
  unfold level
  split_ifs <;> omega

/-- The complete analytic descriptor rule for the existing refined packed joint table. -/
theorem refined_group_errors_of_anchors (at29 : ThetaAnchor ((2:ℝ)^29)) (at30 : ThetaAnchor ((2:ℝ)^30))
    {i : ℕ} (first : 320 ≤ i) (bound : i<372) : MixedReciprocalError (level i) (level (i+1)) := by
  have lo := score_from320 first
  have hi := score_from320 (i:=i+1) (by omega)
  have order : level i ≤ level (i+1) := by omega
  have span : level (i+1) ≤ level i+64 := by omega
  by_cases early : i ≤ 323
  · exact compact_mixed_through3584 (by omega) order (by omega)
  by_cases late : 330 ≤ i
  · exact greaves_mixed_error_31 TailPrimeInputsRH.rh (by omega) order span
  obtain ⟨x,y,z,w⟩ := mixed_four_of_theta_anchors at29 at30
  interval_cases i
  · exact greaves_mixed_error_3584 TailPrimeInputsRH.rh
  · exact x
  · exact y
  · exact z
  · exact w
  · exact greaves_mixed_error_3904 TailPrimeInputsRH.rh

theorem mixed_first_pair_verified :
    MixedReciprocalError 3648 3712 ∧ MixedReciprocalError 3712 3776 :=
  mixed_first_pair_of_anchor theta_anchor29

theorem refined_group_errors_of_anchor30 (at30 : ThetaAnchor ((2:ℝ)^30))
    {i : ℕ} (first : 320 ≤ i) (bound : i<372) : MixedReciprocalError (level i) (level (i+1)) :=
  refined_group_errors_of_anchors theta_anchor29 at30 first bound

#print axioms mixed_first_pair_verified
#print axioms refined_group_errors_of_anchor30
#print axioms mixed_four_of_theta_anchors
#print axioms refined_group_errors_of_anchors

end OppermannP2.SchoenfeldUpstream
