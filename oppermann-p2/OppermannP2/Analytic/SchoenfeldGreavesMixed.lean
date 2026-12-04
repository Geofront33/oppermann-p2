import OppermannP2.Analytic.SchoenfeldShortIntegrated
import OppermannP2.Analytic.SchoenfeldSieveInputs

/-! The short reciprocal estimate at the lower part of the analytic Greaves bank. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev MeasureTheory LegendreP2 DusartReduction
open private signed_endpoints integrated_theta_abs area_cap radiusDensity
  from OppermannP2.Analytic.SchoenfeldShortIntegrated
open private JointDusart.log_pow_div_sqrt from OppermannP2.Analytic.JointDusart
open private HalfGreaves.loglog_edge from OppermannP2.HalfGreavesMarks
open private edge_mon from LegendreP2.GreavesAnalyticGroup

noncomputable section

private theorem base_log : 21.4 ≤ log ((2:ℝ)^31) ∧ log ((2:ℝ)^31) ≤ 21.5 := by
  rw [log_pow]
  norm_num only [Nat.cast_ofNat]
  exact ⟨by linarith only [log_two_gt_d9], by linarith only [log_two_lt_d9]⟩

private theorem short_reciprocal_31 (rh : RiemannHypothesis) {a b : ℝ}
    (ha : (2:ℝ)^31 ≤ a) (ab : a ≤ b) (short : log b-log a ≤ 1/2) :
    |D b-D a| ≤ 0.085*(log a/sqrt a) := by
  have a1 := (by norm_num : (1:ℝ) < 2^31).trans_le ha
  have ap := zero_lt_one.trans a1
  have lp := log_pos a1
  have sp := sqrt_pos.mpr ap
  have minimum : (2:ℝ)^25 ≤ a := (by norm_num : (2:ℝ)^25 ≤ 2^31).trans ha
  rw [difference a1 ab]
  refine (abs_add_le _ _).trans ?_
  have e := signed_endpoints rh minimum ab
  have z := integrated_theta_abs rh minimum ab
  have area := area_cap a1 ab short
  have lower : (21.4:ℝ) ≤ log a := base_log.1.trans (log_le_log (by positivity) ha)
  have sum : 0.08*(log a/sqrt a)+1.02/(sqrt a*log a)+
      (0.11+2.0825*0.5)*radiusDensity a ≤ 0.085*(log a/sqrt a) := by
    unfold radiusDensity
    have q := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 21.4) lower 2
    have r := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 21.4) lower 3
    generalize log a=l at lp lower q r ⊢
    generalize sqrt a=s at sp ⊢
    field_simp [sp.ne',lp.ne']
    nlinarith only [lower,q,r]
  linarith only [e,z,area,sum]

theorem greaves_mixed_error_31 (rh : RiemannHypothesis) {a b : ℕ}
    (ha : 3968 ≤ a) (ab : a ≤ b) (span : b ≤ a+64) :
    |Cutpoints.cumulative ⌊Cutpoints.edge b⌋₊ - Cutpoints.cumulative ⌊Cutpoints.edge a⌋₊ -
      (log (b:ℝ)-log (a:ℝ))| ≤ (2/5:ℝ)/(log (Cutpoints.edge a))^3 := by
  let A := Cutpoints.edge a
  let B := Cutpoints.edge b
  have ord : A ≤ B := rpow_le_rpow_of_exponent_le (by norm_num)
    (div_le_div_of_nonneg_right (by exact_mod_cast ab) (by norm_num))
  have base : (2:ℝ)^31 ≤ A := by
    unfold A Cutpoints.edge
    rw [← rpow_natCast]
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    push_cast
    have h : (3968:ℝ) ≤ a := by exact_mod_cast ha
    linarith only [h]
  have short : log B-log A ≤ 1/2 := by
    have w : (b:ℝ) ≤ (a:ℝ)+64 := by exact_mod_cast span
    have diff : ((b:ℝ)-a)/128 ≤ 1/2 := by linarith only [w]
    have mul := mul_le_mul_of_nonneg_right diff (log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    unfold A B Cutpoints.edge
    rw [log_rpow (by norm_num), log_rpow (by norm_num)]
    linarith only [mul,log_two_lt_d9]
  have aLog := base_log.1.trans (log_le_log (by positivity) base)
  have lp : 0 < log A := by linarith only [aLog]
  have ratio := JointDusart.log_pow_div_sqrt (k:=4) (by decide)
    (by positivity : (0:ℝ) < 2^31) ((by norm_num : (2:ℝ)*(4:ℕ) ≤ 21.4).trans base_log.1) base
  have ss : (46340:ℝ) ≤ sqrt ((2:ℝ)^31) := le_sqrt_of_sq_le (by norm_num)
  have base_ratio : (log ((2:ℝ)^31))^4/sqrt ((2:ℝ)^31) ≤ (21.5:ℝ)^4/46340 := by
    refine (div_le_div_of_nonneg_right
      (pow_le_pow_left₀ ((by norm_num : (0:ℝ) ≤ 21.4).trans base_log.1) base_log.2 4)
      (sqrt_nonneg _)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) ss
  have raw := short_reciprocal_31 rh base ord short
  have budget : 0.085*(log A/sqrt A) ≤ (2/5:ℝ)/(log A)^3 := by
    apply (le_div_iff₀ (pow_pos lp 3)).mpr
    rw [show (2:ℝ)/5=0.4 by norm_num,
      show 0.085*(log A/sqrt A)*(log A)^3 = 0.085*((log A)^4/sqrt A) by ring]
    exact (mul_le_mul_of_nonneg_left (ratio.trans base_ratio) (by norm_num)).trans (by norm_num)
  have pa : (0:ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have pb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  dsimp [D,A,B] at raw
  rw [HalfGreaves.loglog_edge pa,HalfGreaves.loglog_edge pb] at raw
  have change_endpoint :
      Cutpoints.cumulative ⌊Cutpoints.edge b⌋₊ - (log (b:ℝ)-log 128+log (log 2)) -
        (Cutpoints.cumulative ⌊Cutpoints.edge a⌋₊ - (log (a:ℝ)-log 128+log (log 2))) =
      Cutpoints.cumulative ⌊Cutpoints.edge b⌋₊ - Cutpoints.cumulative ⌊Cutpoints.edge a⌋₊ -
        (log (b:ℝ)-log (a:ℝ)) := by ring
  rw [change_endpoint] at raw
  exact raw.trans budget

theorem greaves_mixed_error_25 {a b : ℕ} (ha : 2816 ≤ a) (ab : a ≤ b)
    (span : b ≤ a+64) (endAt : b ≤ 3200) :
    |Cutpoints.cumulative ⌊Cutpoints.edge b⌋₊ - Cutpoints.cumulative ⌊Cutpoints.edge a⌋₊ -
      (log (b:ℝ)-log (a:ℝ))| ≤ (2/5:ℝ)/(log (Cutpoints.edge a))^3 := by
  refine HalfGreaves.analytic_group_error_of_local ha ab span (fun t ht => ?_)
  have lo := (edge_mon ha).trans ht.1
  have hi := ht.2.trans (edge_mon endAt)
  have start : Cutpoints.edge (2816:ℕ) = (2:ℝ)^22 := by
    norm_num [Cutpoints.edge, show (2816:ℝ)/128 = (22:ℕ) by norm_num, Real.rpow_natCast]
  have stop : Cutpoints.edge (3200:ℕ) = SparsePsiEarly.bound := by
    norm_num [Cutpoints.edge, SparsePsiEarly.bound,
      show (3200:ℝ)/128 = (25:ℕ) by norm_num, Real.rpow_natCast]
  rw [start] at lo
  rw [stop] at hi
  have band := SparsePsiEarly.theta_both ((by norm_num : (1427:ℝ) ≤ 2^22).trans lo) hi
  unfold E
  constructor <;> linarith only [band.1,band.2,sqrt_nonneg t]

#print axioms greaves_mixed_error_31
#print axioms greaves_mixed_error_25

end

end OppermannP2.SchoenfeldUpstream
