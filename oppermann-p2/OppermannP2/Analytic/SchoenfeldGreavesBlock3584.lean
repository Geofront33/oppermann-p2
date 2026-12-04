import OppermannP2.Analytic.SchoenfeldGreavesMixedGroups
import OppermannP2.Analytic.SchoenfeldJointAnchored

/-! Use the checked compact Chebyshev endpoint at `2^28` and the
integrated error over the next half-score interval. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev MeasureTheory LegendreP2 Cutpoints DusartReduction
open private endpoint endpoint_upper from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private left_le logC sqrtC theta_C_lower from OppermannP2.Analytic.SchoenfeldBJSTail
open private theta_splice_le from OppermannP2.Analytic.SchoenfeldJointAnchored
open private radiusDensity area_cap integrated_theta_abs
  from OppermannP2.Analytic.SchoenfeldShortIntegrated
open private ButheTransfer.le_root_of_pow_le from OppermannP2.Analytic.ButheTransfer
open private HalfGreaves.loglog_edge from OppermannP2.HalfGreavesMarks

noncomputable section

private abbrev lowerEdge : ℝ := (2:ℝ)^28
private abbrev upperEdge : ℝ := edge (3648:ℕ)

private theorem start_word : -(g lowerEdge*E lowerEdge) ≤ 0.0000107 := by
  have pos : 0 < log lowerEdge := log_pos (by norm_num)
  unfold g E
  rw [show -((lowerEdge*log lowerEdge)⁻¹*(theta lowerEdge-lowerEdge)) =
      (lowerEdge-theta lowerEdge)/(lowerEdge*log lowerEdge) by rw [div_eq_mul_inv]; ring]
  apply (div_le_iff₀ (by positivity : 0<lowerEdge*log lowerEdge)).mpr
  have low := theta_C_lower
  have lg := logC.1
  change (268380000:ℝ) ≤ theta lowerEdge at low
  change (19.407:ℝ) ≤ log lowerEdge at lg
  norm_num [lowerEdge] at low lg ⊢
  linarith only [low,lg]

theorem greaves_mixed_error_3584 (rh : RiemannHypothesis) : MixedReciprocalError 3584 3648 := by
  have edgeStart : edge (3584:ℕ)=lowerEdge := by
    norm_num [edge,lowerEdge,←rpow_natCast]
  have edgeEnd : upperEdge=(2:ℝ)^(57/2:ℝ) := by norm_num [upperEdge,edge]
  have order : lowerEdge ≤ upperEdge := by
    rw [edgeEnd,show lowerEdge=(2:ℝ)^28 from rfl,←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have rootB : (19483:ℝ) ≤ sqrt upperEdge := by
    rw [edgeEnd,sqrt_eq_rpow,←rpow_mul (by norm_num)]
    have exactRoot := ButheTransfer.le_root_of_pow_le (d:=4) (by norm_num : (0:ℝ)≤19483)
      (by decide) (by norm_num : (19483:ℝ)^4 ≤ 2^57)
    rw [←rpow_natCast,←rpow_mul (by norm_num)] at exactRoot
    convert exactRoot using 2 <;> norm_num
  have logB : (19.75:ℝ)≤log upperEdge ∧ log upperEdge≤19.76 := by
    rw [edgeEnd,log_rpow (by norm_num)]
    constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]
  have rootPos : 0<sqrt upperEdge := (by norm_num : (0:ℝ)<19483).trans_le rootB
  have logPos : 0<log upperEdge := (by norm_num : (0:ℝ)<19.75).trans_le logB.1
  have right : g upperEdge*E upperEdge ≤ 0.0000381 := by
    have est := endpoint_upper rh ((by norm_num : (33554432:ℝ)≤lowerEdge).trans order)
    have inv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤0.98) logPos logB.2
    unfold endpoint at est
    calc
      _ ≤ _ := est
      _ ≤ (0.04*19.76-0.98/19.76)/sqrt upperEdge :=
        div_le_div_of_nonneg_right (by linarith only [inv,logB.2]) rootPos.le
      _ ≤ (0.04*19.76-0.98/19.76)/19483 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) rootB
      _ ≤ _ := by norm_num
  have negRight : -(g upperEdge*E upperEdge) ≤ 0.0000459 := by
    have est := left_le rh order (prime_power_cap rh ((by norm_num : (2:ℝ)^25≤lowerEdge).trans order))
    have inv := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)<19.75) logB.1
    calc
      _ ≤ _ := est
      _ ≤ (0.04*19.76+2/19.75)/sqrt upperEdge :=
        div_le_div_of_nonneg_right (by linarith only [inv,logB.2]) rootPos.le
      _ ≤ (0.04*19.76+2/19.75)/19483 :=
        div_le_div_of_nonneg_left (by norm_num) (by norm_num) rootB
      _ ≤ _ := by norm_num
  have left : g lowerEdge*E lowerEdge ≤ 0 := by
    unfold g E
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr theta_splice_le)
  have start : 1<lowerEdge := by norm_num
  have short := area_cap start order (by linarith only [logB.2,logC.1])
  have rawArea := integrated_theta_abs rh (by norm_num : (2:ℝ)^25≤lowerEdge) order
  have radius : radiusDensity lowerEdge ≤ (1+19.409)/(16384*(19.407)^2) := by
    unfold radiusDensity
    rw [sqrtC]
    exact (div_le_div_of_nonneg_right (by linarith only [logC.2]) (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) logC.1 2) (by norm_num)))
  have area : |∫ t in lowerEdge..upperEdge,kernel t*E t| ≤ 0.0000039 := by
    have cost : (0.11+2.0825*0.5)*((1+19.409)/(16384*(19.407)^2)) ≤ (0.0000039:ℝ) := by norm_num
    linarith only [short,rawArea,radius,cost]
  have budget : (0.000053:ℝ) ≤ (2/5)/(log lowerEdge)^3 :=
    (by norm_num : (0.000053:ℝ) ≤ (2/5)/(19.409)^3).trans
      (div_le_div_of_nonneg_left (by norm_num) (pow_pos (log_pos start) 3)
        (pow_le_pow_left₀ (log_pos start).le logC.2 3))
  have estimate : |D upperEdge-D lowerEdge| ≤ (2/5:ℝ)/(log lowerEdge)^3 := by
    rw [difference start order,abs_le]
    obtain ⟨lowArea,highArea⟩ := abs_le.mp area
    constructor
    · rw [sub_eq_add_neg]
      exact (neg_le_neg budget).trans ((by norm_num : (-0.000053:ℝ) ≤ (-0.0000459+0)+ -0.0000039).trans
        (add_le_add (add_le_add (neg_le.mp negRight) (neg_nonneg.mpr left)) lowArea))
    · rw [sub_eq_add_neg]
      exact (add_le_add (add_le_add right start_word) highArea).trans
        ((by norm_num : (0.0000381:ℝ)+0.0000107+0.0000039 ≤ 0.000053).trans budget)
  rw [←edgeStart] at estimate
  dsimp only [D,upperEdge] at estimate
  rw [HalfGreaves.loglog_edge (by norm_num : (0:ℝ)<((3648:ℕ):ℝ)),
    HalfGreaves.loglog_edge (by norm_num : (0:ℝ)<((3584:ℕ):ℝ))] at estimate
  unfold MixedReciprocalError
  convert estimate using 2
  ring

#print axioms greaves_mixed_error_3584

end
end OppermannP2.SchoenfeldUpstream
