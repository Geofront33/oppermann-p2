import OppermannP2.HalfGreavesMarks
import LegendreP2.GreavesAnalyticGroup

/-! The archived 64-score analytic Greaves groups only require the
corrected finite-height Chebyshev estimate. The two-sided bound follows
from the signed endpoint term and the short interval of integration. -/

namespace OppermannP2.HalfGreaves
open Finset Real MeasureTheory
open LegendreP2.Cutpoints (edge cumulative)
open LegendreP2.DusartReduction (D E g kernel difference)
open LegendreP2.Greaves.Analytic (error low high least group)
open LegendreP2.Greaves (GroupCertificate)
open LegendreP2.MarkBuckets (bucket bucket_eq)
open LegendreP2.FiniteSieve (scored_iff)
open LegendreP2.FiniteTriangle (up_real)
open LegendreP2
open ExplicitPrimeEstimates (ThetaRoot)
open private kernel_continuous from OppermannP2.Analytic.ExplicitPrimeEstimates
open private error_bound floor_bound edge_mon from LegendreP2.GreavesAnalyticGroup
open private loglog_edge base_edge from OppermannP2.HalfGreavesMarks

noncomputable section

theorem root_difference_short_of_local {a b : ℝ} (ha : 1427 ≤ a)
    (ab : a ≤ b) (short : b ≤ 3*a/2) (hlog : 15 ≤ log a)
    (root : ∀ t ∈ Set.Icc a b, -(1.95*sqrt t) ≤ E t ∧ E t ≤ 0) :
    |D b - D a| ≤ 3/(log a * sqrt a) := by
  have a1 : 1 < a := by linarith
  have a0 : 0 < a := by linarith
  have la : 0 < log a := by linarith
  have sa := sqrt_pos_of_pos a0
  let A : ℝ := 1.95/(log a * sqrt a)
  let C : ℝ := 2.08/(a * (log a * sqrt a))
  have cn : 0 ≤ C := by dsimp [C]; positivity
  have endp (t : ℝ) (ht : t ∈ Set.Icc a b) :
      -A ≤ g t * E t ∧ g t * E t ≤ 0 := by
    have t0 := a0.trans_le ht.1
    have lt := log_pos (a1.trans_le ht.1)
    have st := sqrt_pos_of_pos t0
    obtain ⟨lo, hi⟩ := root t ht
    have gn : 0 ≤ g t := by unfold g; positivity
    have small : g t * (1.95*sqrt t) ≤ A := by
      calc
        _ = 1.95/(log t*sqrt t) := by
          unfold g
          field_simp [lt.ne', st.ne', t0.ne']
          nlinarith only [sq_sqrt t0.le]
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (mul_pos la sa)
          (mul_le_mul (log_le_log a0 ht.1) (sqrt_le_sqrt ht.1) sa.le lt.le)
    have lower := mul_le_mul_of_nonneg_left lo gn
    exact ⟨by linarith only [lower, small], mul_nonpos_of_nonneg_of_nonpos gn hi⟩
  have point (t : ℝ) (ht : t ∈ Set.Icc a b) :
      -C ≤ kernel t * E t ∧ kernel t * E t ≤ 0 := by
    have t0 := a0.trans_le ht.1
    have lt := log_pos (a1.trans_le ht.1)
    have st := sqrt_pos_of_pos t0
    have kn : 0 ≤ kernel t := by unfold kernel; positivity
    obtain ⟨lo, hi⟩ := root t ht
    have ratio : (log t)⁻¹ ≤ (15:ℝ)⁻¹ :=
      inv_anti₀ (by norm_num) (hlog.trans (log_le_log a0 ht.1))
    have num : 1.95*(1 + (log t)⁻¹) ≤ (2.08:ℝ) := by linarith only [ratio]
    have denom : a*(log a*sqrt a) ≤ t*(log t*sqrt t) :=
      mul_le_mul ht.1 (mul_le_mul (log_le_log a0 ht.1) (sqrt_le_sqrt ht.1) sa.le lt.le)
        (by positivity) t0.le
    have bound : kernel t*(1.95*sqrt t) ≤ C := by
      calc
        _ = (1.95*(1+(log t)⁻¹))/(t*(log t*sqrt t)) := by
          unfold kernel
          field_simp [lt.ne', st.ne', t0.ne']
          rw [sq_sqrt t0.le]
          ring
        _ ≤ 2.08/(t*(log t*sqrt t)) :=
          div_le_div_of_nonneg_right num (by positivity)
        _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) denom
    have lb := mul_le_mul_of_nonneg_left lo kn
    exact ⟨by linarith only [lb, bound], mul_nonpos_of_nonneg_of_nonpos kn hi⟩
  have ki : IntervalIntegrable (fun t => kernel t * E t) volume a b :=
    (Chebyshev.theta_mono.intervalIntegrable.sub (continuous_id.intervalIntegrable a b)).continuousOn_mul
      (kernel_continuous a1 ab)
  have lowI := intervalIntegral.integral_mono_on ab intervalIntegrable_const ki
    (fun t ht => (point t ht).1)
  have highI := intervalIntegral.integral_mono_on ab ki intervalIntegrable_const
    (fun t ht => (point t ht).2)
  rw [intervalIntegral.integral_const, smul_eq_mul] at lowI highI
  have small := mul_le_mul_of_nonneg_right (by linarith : b-a ≤ a/2) cn
  have half : (a/2)*C = 1.04/(log a*sqrt a) := by
    dsimp [C]
    field_simp [a0.ne', la.ne', sa.ne']
    ring
  rw [half] at small
  have eq := difference a1 ab
  obtain ⟨beg, beg'⟩ := endp a ⟨le_rfl, ab⟩
  obtain ⟨fin, fin'⟩ := endp b ⟨ab, le_rfl⟩
  have halfscale : 0 ≤ (0.01:ℝ)/(log a*sqrt a) := by positivity
  dsimp only [A] at beg fin
  rw [abs_le]
  simp only [mul_neg, mul_zero] at lowI highI
  simp only [div_eq_mul_inv] at beg fin small halfscale ⊢
  constructor <;> linarith only [eq, beg, beg', fin, fin', lowI, highI, small, halfscale]

theorem root_difference_short (root : ThetaRoot) {a b : ℝ} (ha : 1427 ≤ a)
    (ab : a ≤ b) (short : b ≤ 3*a/2) (hb : b ≤ 10^19)
    (hlog : 15 ≤ log a) : |D b - D a| ≤ 3/(log a * sqrt a) :=
  root_difference_short_of_local ha ab short hlog
    (fun t ht => root t (ha.trans ht.1) (ht.2.trans hb))

private theorem score_root_growth {s : ℕ} (hs : 2816 ≤ s) :
    2048*((s:ℝ)/2816)^2 ≤ sqrt (edge s) := by
  have hs' : (2816:ℝ) ≤ s := by exact_mod_cast hs
  let y := ((s:ℝ)-2816)*log 2/512
  have leY : ((s:ℝ)-2816)/2816 ≤ y := by
    have coef : (1:ℝ)/2816 ≤ log 2/512 := by linarith only [Real.log_two_gt_d9]
    calc
      _ = ((s:ℝ)-2816)*(1/2816) := by ring
      _ ≤ ((s:ℝ)-2816)*(log 2/512) :=
        mul_le_mul_of_nonneg_left coef (sub_nonneg.mpr hs')
      _ = y := by dsimp [y]; ring
  have ey : (s:ℝ)/2816 ≤ exp y := by linarith only [leY, add_one_le_exp y]
  have pq := pow_le_pow_left₀ (by positivity : 0 ≤ (s:ℝ)/2816) ey 2
  have eq : sqrt (edge s) = 2048*(exp y)^2 := by
    rw [sqrt_eq_rpow, edge, ← rpow_mul (by norm_num : (0:ℝ) ≤ 2), ← exp_nat_mul]
    have id : ((s:ℝ)/128)*(1/2)=11+((s:ℝ)-2816)/256 := by ring
    rw [id, rpow_add (by norm_num : (0:ℝ) < 2)]
    have pow' : (2:ℝ)^(11:ℝ) = 2048 := by
      rw [show (11:ℝ) = ((11:ℕ):ℝ) by norm_num, rpow_natCast]; norm_num
    rw [pow', rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [show log 2 * (((s:ℝ)-2816)/256) = (↑(2:ℕ):ℝ)*y by dsimp [y]; ring]
  rw [eq]
  exact mul_le_mul_of_nonneg_left pq (by norm_num)

theorem analytic_group_error_of_local {a b : ℕ}
    (ha : 2816 ≤ a) (ab : a ≤ b) (width : b ≤ a+64)
    (root : ∀ t ∈ Set.Icc (edge a) (edge b), -(1.95*sqrt t) ≤ E t ∧ E t ≤ 0) :
    |cumulative ⌊edge b⌋₊ - cumulative ⌊edge a⌋₊ - (log (b:ℝ)-log (a:ℝ))| ≤
      (2/5:ℝ)/(log (edge a))^3 := by
  have ap : 0 < a := by omega
  have ar : 0 < (a:ℝ) := by exact_mod_cast ap
  have br : 0 < (b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have ha' : (2816:ℝ) ≤ a := by exact_mod_cast ha
  have e0 : edge (2816:ℕ) = (2:ℝ)^22 := base_edge
  have large : (1427:ℝ) ≤ edge a := by
    have := edge_mon ha
    rw [e0] at this
    exact (by norm_num : (1427:ℝ) ≤ 2^22).trans this
  have ord := edge_mon ab
  have short : edge b ≤ 3*edge a/2 := by
    have wr : (b:ℝ) ≤ (a:ℝ)+64 := by exact_mod_cast width
    rw [show edge b = edge a * (2:ℝ)^(((b:ℝ)-a)/128) by
      unfold edge
      rw [← rpow_add (by norm_num : (0:ℝ) < 2)]
      congr 1
      ring]
    have rle := rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
      (show ((b:ℝ)-a)/128 ≤ 1/2 by linarith)
    have rt : (2:ℝ)^((1:ℝ)/2) ≤ 3/2 := by
      rw [← sqrt_eq_rpow]
      exact Real.sqrt_le_iff.mpr (by norm_num)
    have ee : 0 ≤ edge a := by unfold edge; positivity
    linarith only [mul_le_mul_of_nonneg_left (rle.trans rt) ee]
  have la : 15 ≤ log (edge a) := by
    have h : log (edge (2816:ℕ)) ≤ log (edge a) :=
      log_le_log (by rw [e0]; positivity) (edge_mon ha)
    rw [e0, Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h, log_two_gt_d9]
  have la' : log (edge a) ≤ 15.4*((a:ℝ)/2816) := by
    rw [edge, log_rpow (by norm_num)]
    have h := mul_le_mul_of_nonneg_right (by linarith only [log_two_lt_d9] : log 2 ≤ 0.7)
      (show (0:ℝ) ≤ (a:ℝ)/128 by positivity)
    linarith only [h]
  have sq := score_root_growth ha
  have hi : 3*(log (edge a))^2 ≤ (2/5:ℝ)*sqrt (edge a) := by
    have t := pow_le_pow_left₀ (by linarith : (0:ℝ) ≤ log (edge a)) la' 2
    have nn := sq_nonneg ((a:ℝ)/2816)
    nlinarith only [t, sq, nn]
  have core := root_difference_short_of_local large ord short la root
  unfold D at core
  rw [loglog_edge br, loglog_edge ar] at core
  have rpos : 0 < log (edge a) := by linarith
  have spos : 0 < sqrt (edge a) := by apply sqrt_pos_of_pos; linarith
  have comp : (3:ℝ)/(log (edge a)*sqrt (edge a)) ≤ (2/5:ℝ)/(log (edge a))^3 := by
    apply (div_le_div_iff₀ (mul_pos rpos spos) (pow_pos rpos 3)).mpr
    linear_combination log (edge a) * hi
  have eq :
      cumulative ⌊edge b⌋₊ - cumulative ⌊edge a⌋₊ - (log (b:ℝ)-log (a:ℝ)) =
      cumulative ⌊edge b⌋₊ - (log (b:ℝ)-log 128+log (log 2)) -
        (cumulative ⌊edge a⌋₊-(log (a:ℝ)-log 128+log (log 2))) := by ring
  rw [eq]
  exact core.trans comp

theorem analytic_group_error (root : ThetaRoot) {a b : ℕ}
    (ha : 2816 ≤ a) (ab : a ≤ b) (width : b ≤ a+64) (hb : b ≤ 6656) :
    |cumulative ⌊edge b⌋₊ - cumulative ⌊edge a⌋₊ - (log (b:ℝ)-log (a:ℝ))| ≤
      (2/5:ℝ)/(log (edge a))^3 := by
  have large : (1427:ℝ) ≤ edge a := by
    have e0 : edge (2816:ℕ) = (2:ℝ)^22 := base_edge
    have h := edge_mon ha
    rw [e0] at h
    exact (by norm_num : (1427:ℝ) ≤ 2^22).trans h
  have small : edge b ≤ (10:ℝ)^19 := by
    apply (edge_mon hb).trans
    norm_num [edge, show (6656:ℝ)/128 = (52:ℕ) by norm_num, Real.rpow_natCast]
  exact analytic_group_error_of_local ha ab width
    (fun t ht => root t (large.trans ht.1) (ht.2.trans small))

theorem analytic_mass_bounds_of_error (Q : ℕ) {a b : ℕ}
    (ha : 2816≤a) (ab : a≤b) (hb : b≤6656)
    (error_bound' :
      |cumulative ⌊edge b⌋₊ - cumulative ⌊edge a⌋₊ - (log (b:ℝ)-log (a:ℝ))| ≤
        (2/5:ℝ)/(log (edge a))^3) :
    (low Q a b:ℝ) ≤ Q*∑p∈bucket a b,(p:ℝ)⁻¹ ∧
      (Q:ℝ)*(∑p∈bucket a b,(p:ℝ)⁻¹)≤high Q a b := by
  have ap : 0<a := by omega
  have ar : 0<(a:ℝ) := by exact_mod_cast ap
  have br : 0<(b:ℝ) := by exact_mod_cast (by omega : 0<b)
  have bd := abs_le.mp error_bound'
  have sum : (∑p∈bucket a b,(p:ℝ)⁻¹)=cumulative ⌊edge b⌋₊-cumulative ⌊edge a⌋₊ := by
    rw [bucket_eq _ _ (by omega) (by omega),←PrimeMass.bin_eq (Nat.floor_mono (edge_mon ab))]
    simp [one_div]
  let g := b-a
  have gr : (g:ℝ)=(b:ℝ)-a := Nat.cast_sub ab
  have lr : Real.log b-Real.log a=Real.log (1+g/a) := by
    rw [←Real.log_div br.ne' ar.ne',gr];congr 1;field_simp;ring
  have xnn := div_nonneg (Nat.cast_nonneg (α:=ℝ) g) ar.le
  have l1 := (DyadicPrimeMass.log_bounds xnn).1
  have u1 := Real.log_le_sub_one_of_pos (show 0<(1+(g:ℝ)/a) by linarith)
  rw [lr,←sum] at bd
  let S := ∑p∈bucket a b,(p:ℝ)⁻¹
  have q := Nat.cast_nonneg (α:=ℝ) Q
  have ll : (Q:ℝ)*(g/a-((g:ℝ)/a)^2/2) - Q*((2/5)/(Real.log (edge a))^3)≤Q*S :=
    by dsimp [S];nlinarith only [mul_le_mul_of_nonneg_left l1 q,mul_le_mul_of_nonneg_left bd.1 q]
  have uu : (Q:ℝ)*g/a ≤ (Elementary.up (Q*g) a:ℝ) := by simpa using up_real (Q*g) a ap
  have uh : (Q:ℝ)*S≤Q*g/a+Q*((2/5)/(Real.log (edge a))^3) := by
    dsimp [S];rw [mul_div_assoc];nlinarith only [mul_le_mul_of_nonneg_left u1 q,mul_le_mul_of_nonneg_left bd.2 q]
  have er := error_bound Q ap
  have fl := floor_bound (Q*g) a ap
  have ce := up_real (Q*g^2) (2*a^2) (by positivity)
  push_cast at fl ce
  have lower : ((Q*g/a:ℕ):ℝ)-(Elementary.up (Q*g^2) (2*a^2):ℝ)-error Q a≤Q*S := by
    ring_nf at ll fl ce er ⊢
    linarith only [ll,fl,ce,er]
  have sn : 0≤(Q:ℝ)*S := mul_nonneg q (sum_nonneg fun _ _=>by positivity)
  constructor
  · change ((Q*g/a-Elementary.up (Q*g^2) (2*a^2)-error Q a:ℕ):ℝ)≤Q*S
    rw [Nat.sub_sub]
    by_cases le : Elementary.up (Q*g^2) (2*a^2)+error Q a≤Q*g/a
    · rw [Nat.cast_sub le,Nat.cast_add];linarith only [lower]
    · simpa [Nat.sub_eq_zero_of_le (by omega : Q*g/a≤Elementary.up (Q*g^2) (2*a^2)+error Q a)] using sn
  · unfold high;push_cast;exact uh.trans (add_le_add uu er)

theorem analytic_mass_bounds (root : ThetaRoot) (Q : ℕ) {a b : ℕ}
    (ha : 2816≤a) (ab : a≤b) (width : b≤a+64) (hb : b≤6656) :
    (low Q a b:ℝ) ≤ Q*∑p∈bucket a b,(p:ℝ)⁻¹ ∧
      (Q:ℝ)*(∑p∈bucket a b,(p:ℝ)⁻¹)≤high Q a b :=
  analytic_mass_bounds_of_error Q ha ab hb (analytic_group_error root ha ab width hb)

theorem analytic_certificate_of_error {Q top a b : ℕ} (hq : 0<Q)
    (ha : 2816≤a) (ab : a≤b) (hb : b≤6656)
    (error_bound' :
      |cumulative ⌊edge b⌋₊ - cumulative ⌊edge a⌋₊ - (log (b:ℝ)-log (a:ℝ))| ≤
        (2/5:ℝ)/(log (edge a))^3) :
    GroupCertificate Q top (bucket a b) (group Q top a b) 1 := by
  have bp : 0<b := by omega
  have X : 0<least a := by unfold least;positivity
  have size : (least a:ℝ)≤edge a := by
    change ((2^min 40 (a/128):ℕ):ℝ)≤(2:ℝ)^((a:ℝ)/128)
    push_cast;rw [←Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      ((Nat.cast_le.mpr (min_le_right _ _)).trans (by simpa using floor_bound a 128 (by decide)))
  have bounds := analytic_mass_bounds_of_error Q ha ab hb error_bound'
  refine ⟨bp,?_,?_,?_,?_⟩
  · intro impossible; change (top/b+1)*b≤top at impossible
    exact False.elim ((Nat.lt_mul_div_succ top bp).not_ge (by simpa [Nat.mul_comm] using impossible))
  · intro p hp;exact (mem_filter.mp hp).2.1
  · intro p hp;exact (scored_iff p b).mpr (mem_filter.mp hp).2.2.2.le
  · intro i _
    simpa [group] using Elementary.reciprocal_enclose (bucket a b) hq X
      (fun p hp => Nat.cast_le.mp (size.trans (mem_filter.mp hp).2.2.1)) bounds.1 bounds.2 i

theorem analytic_certificate (root : ThetaRoot) {Q top a b : ℕ} (hq : 0<Q)
    (ha : 2816≤a) (ab : a≤b) (width : b≤a+64) (hb : b≤6656) :
    GroupCertificate Q top (bucket a b) (group Q top a b) 1 :=
  analytic_certificate_of_error hq ha ab hb (analytic_group_error root ha ab width hb)

end

end OppermannP2.HalfGreaves
