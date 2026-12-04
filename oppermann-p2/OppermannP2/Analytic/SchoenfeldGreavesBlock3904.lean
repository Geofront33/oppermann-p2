import OppermannP2.Analytic.SchoenfeldGreavesMixedGroups
import OppermannP2.Analytic.SchoenfeldCompact
import OppermannP2.Analytic.SchoenfeldBJSTail

/-! The first score band below `2^31` admits a two-sided analytic estimate
using the two separate endpoint signs and the shorter prime-power correction. -/

namespace OppermannP2.SchoenfeldUpstream

open Real Chebyshev MeasureTheory LegendreP2 Cutpoints DusartReduction
open private endpoint endpoint_upper
  from OppermannP2.Analytic.SchoenfeldGreavesNoPsi
open private left_le from OppermannP2.Analytic.SchoenfeldBJSTail
open private radiusDensity area_cap integrated_theta_abs
  from OppermannP2.Analytic.SchoenfeldShortIntegrated
open private smallPsi from OppermannP2.Analytic.SchoenfeldCompact
open private ButheTransfer.le_root_of_pow_le from OppermannP2.Analytic.ButheTransfer
open private HalfGreaves.loglog_edge from OppermannP2.HalfGreavesMarks

noncomputable section

private theorem compact_prime_powers {x : ℝ} (lo : (2:ℝ)^30 ≤ x) (hi : x ≤ (2:ℝ)^32) :
    psi x-theta x ≤ 1.15*sqrt x := by
  have xp : 0<x := (by norm_num : (0:ℝ)<2^30).trans_le lo
  let u := x^(3:ℝ)⁻¹
  let v := x^(5:ℝ)⁻¹
  have sLo : 100 ≤ sqrt x := le_sqrt_of_sq_le ((by norm_num : (100:ℝ)^2 ≤ 2^30).trans lo)
  have sHi : sqrt x ≤ 4195328 := (sqrt_le_sqrt hi).trans (sqrt_le_iff.mpr (by norm_num))
  have uLo : 100 ≤ u := ButheTransfer.le_root_of_pow_le (d:=3) (by norm_num) (by decide)
    ((by norm_num : (100^3:ℝ) ≤ 2^30).trans lo)
  have sixth : (32:ℝ) ≤ x^(6:ℝ)⁻¹ := ButheTransfer.le_root_of_pow_le (d:=6)
    (by norm_num) (by decide) ((by norm_num : (32^6:ℝ) ≤ 2^30).trans lo)
  have uBound : 32*u ≤ sqrt x := calc
    _ ≤ x^(6:ℝ)⁻¹*u := mul_le_mul_of_nonneg_right sixth (by dsimp [u]; positivity)
    _ = _ := by dsimp [u]; rw [←rpow_add xp,sqrt_eq_rpow]; congr 1; norm_num
  have uHi : u ≤ 4195328 := by linarith only [uBound,sHi]
  have tenth : (512:ℝ) ≤ x^(3/10:ℝ) := by
    have bound : (512:ℝ)^10 ≤ x^3 := (by norm_num : (512:ℝ)^10 ≤ (2^30)^3).trans
      (pow_le_pow_left₀ (by positivity) lo 3)
    have power := ButheTransfer.le_root_of_pow_le (d:=10) (by norm_num : (0:ℝ)≤512) (by decide) bound
    rw [←rpow_natCast,←rpow_mul xp.le] at power
    norm_num at power
    exact power
  have vBound : 512*v ≤ sqrt x := calc
    _ ≤ x^(3/10:ℝ)*v := mul_le_mul_of_nonneg_right tenth (by dsimp [v]; positivity)
    _ = _ := by dsimp [v]; rw [←rpow_add xp,sqrt_eq_rpow]; congr 1; norm_num
  have vPsi : psi v ≤ 6*v := by
    have budget : log 4+4 ≤ 6 := by
      rw [show (4:ℝ)=2^2 by norm_num,log_pow]
      norm_num only [Nat.cast_ofNat]
      linarith only [log_two_lt_d9]
    exact (psi_le_const_mul_self (by dsimp [v]; positivity)).trans
      (mul_le_mul_of_nonneg_right budget (by dsimp [v]; positivity))
  have total := psi_sub_theta_le_psi_add_psi_add_psi x
  change psi x-theta x ≤ psi (x^(2:ℝ)⁻¹)+psi u+psi v at total
  rw [show (2:ℝ)⁻¹=1/2 by norm_num,←sqrt_eq_rpow] at total
  linarith only [total,smallPsi sLo sHi, smallPsi uLo uHi,vPsi,uBound,vBound,sqrt_nonneg x]

private theorem endpoint_words (rh : RiemannHypothesis) {x l u s : ℝ}
    (lo : (2:ℝ)^30 ≤ x) (hi : x ≤ (2:ℝ)^32)
    (logLo : l≤log x) (logHi : log x≤u) (rootLo : s ≤ sqrt x)
    (lp : 0<l) (sp : 0<s) (nonneg : 0≤0.04*u-0.98/u) :
    g x*E x≤(0.04*u-0.98/u)/s ∧ -(g x*E x)≤(0.04*u+1.15/l)/s := by
  have xmin : (33554432:ℝ)≤x := (by norm_num : (33554432:ℝ)≤2^30).trans lo
  have pos := lp.trans_le logLo
  have root := sp.trans_le rootLo
  have plusTerm := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤0.98) pos logHi
  have minusTerm := div_le_div_of_nonneg_left (by norm_num : (0:ℝ)≤1.15) lp logLo
  have mint : 0≤(0.04*u+1.15/l) := by have := pos.trans_le logHi; positivity
  have positive := endpoint_upper rh xmin
  have negative := left_le rh ((by norm_num : (2:ℝ)^28 ≤ 2^30).trans lo) (compact_prime_powers lo hi)
  unfold endpoint at positive
  exact ⟨positive.trans ((div_le_div_of_nonneg_right (by linarith only [plusTerm,logHi]) root.le).trans
      (div_le_div_of_nonneg_left nonneg sp rootLo)),
    negative.trans ((div_le_div_of_nonneg_right (by linarith only [minusTerm,logHi]) root.le).trans
      (div_le_div_of_nonneg_left mint sp rootLo))⟩

theorem greaves_mixed_error_3904 (rh : RiemannHypothesis) : MixedReciprocalError 3904 3968 := by
  let a := edge (3904:ℕ)
  let b := edge (3968:ℕ)
  have apow : a=(2:ℝ)^(61/2:ℝ) := by norm_num [a,edge]
  have bpow : b=(2:ℝ)^31 := by norm_num [b,edge,←rpow_natCast]
  have alo : (2:ℝ)^30≤a := by
    rw [apow,←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have ab : a≤b := by
    rw [apow,bpow,←rpow_natCast]
    exact rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have bHi : b≤(2:ℝ)^32 := by rw [bpow]; norm_num
  have logA : (21.14:ℝ)≤log a ∧ log a≤21.15 := by
    rw [apow,log_rpow (by norm_num)]
    constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]
  have logB : (21.48:ℝ)≤log b ∧ log b≤21.49 := by
    rw [bpow,log_pow]
    norm_num only [Nat.cast_ofNat]
    constructor <;> linarith only [log_two_gt_d9,log_two_lt_d9]
  have rootA : (38967:ℝ) ≤ sqrt a := by
    rw [apow,sqrt_eq_rpow,←rpow_mul (by norm_num)]
    have exactRoot := ButheTransfer.le_root_of_pow_le (d:=4) (by norm_num : (0:ℝ)≤38967)
      (by decide) (by norm_num : (38967:ℝ)^4 ≤ 2^61)
    rw [←rpow_natCast,←rpow_mul (by norm_num)] at exactRoot
    convert exactRoot using 2 <;> norm_num
  have rootB : (46340:ℝ) ≤ sqrt b := by rw [bpow]; exact le_sqrt_of_sq_le (by norm_num)
  have ea := endpoint_words rh alo (ab.trans bHi) logA.1 logA.2 rootA (by norm_num) (by norm_num) (by norm_num)
  have eb := endpoint_words rh (alo.trans ab) bHi logB.1 logB.2 rootB (by norm_num) (by norm_num) (by norm_num)
  have a1 : 1 < a := (by norm_num : (1:ℝ)<2^30).trans_le alo
  have integral := integrated_theta_abs rh ((by norm_num : (2:ℝ)^25≤2^30).trans alo) ab
  have area := area_cap a1 ab (by linarith only [logA.1,logB.2])
  have radius : radiusDensity a ≤ (1+21.15)/(38967*(21.14)^2) := by
    unfold radiusDensity
    exact (div_le_div_of_nonneg_right (by linarith only [logA.2]) (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
        (mul_le_mul rootA (pow_le_pow_left₀ (by norm_num) logA.1 2) (by positivity) (by positivity)))
  have cost : |∫ t in a..b,kernel t*E t| ≤
      (0.11+2.0825*0.5)*((1+21.15)/(38967*(21.14)^2)) := by
    linarith only [integral,area,radius]
  have allowed : (2/5:ℝ)/(21.15)^3 ≤ (2/5)/(log a)^3 :=
    div_le_div_of_nonneg_left (by norm_num) (pow_pos (by linarith only [logA.1]) 3)
      (pow_le_pow_left₀ (by linarith only [logA.1]) logA.2 3)
  have estimate : |D b-D a| ≤ (2/5:ℝ)/(log a)^3 := by
    rw [difference a1 ab,abs_le]
    obtain ⟨low,high⟩ := abs_le.mp cost
    constructor
    · have room :
        (0.04*21.15-0.98/21.15)/38967+(0.04*21.49+1.15/21.48)/46340+
          (0.11+2.0825*0.5)*((1+21.15)/(38967*(21.14)^2)) ≤ (2/5:ℝ)/(21.15)^3 := by norm_num
      linarith only [room,allowed,ea.1,eb.2,low]
    · have room :
        (0.04*21.49-0.98/21.49)/46340+(0.04*21.15+1.15/21.14)/38967+
          (0.11+2.0825*0.5)*((1+21.15)/(38967*(21.14)^2)) ≤ (2/5:ℝ)/(21.15)^3 := by norm_num
      linarith only [room,allowed,eb.1,ea.2,high]
  dsimp only [D,a,b] at estimate
  rw [HalfGreaves.loglog_edge (by norm_num : (0:ℝ)<((3968:ℕ):ℝ)),
    HalfGreaves.loglog_edge (by norm_num : (0:ℝ)<((3904:ℕ):ℝ))] at estimate
  unfold MixedReciprocalError
  convert estimate using 2
  ring

#print axioms greaves_mixed_error_3904

end
end OppermannP2.SchoenfeldUpstream
