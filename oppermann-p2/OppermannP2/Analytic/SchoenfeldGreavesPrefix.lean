import OppermannP2.Analytic.SchoenfeldEarlyBJSVerified
import OppermannP2.HalfGreavesMarks

/-! The archived Greaves marked-prime prefix uses the same finite ψ
input as the unbounded BJS product estimate. -/

namespace OppermannP2.SchoenfeldUpstream

open Real LegendreP2 Cutpoints DusartReduction ExplicitPrimeEstimates
open private HalfGreaves.loglog_edge HalfGreaves.base_edge from OppermannP2.HalfGreavesMarks
open private theta_early_signed tail_budget from OppermannP2.Analytic.SchoenfeldEarlyBJS

noncomputable section

theorem greaves_mark_prefix_error_of_early_psi (rh : RiemannHypothesis)
    (early : ButheTransfer.PsiBand (5*10^10) 0.81) (k : ℕ) :
    cumulative ⌊edge (2816+k : ℕ)⌋₊ - cumulative ⌊edge (2816 : ℕ)⌋₊ -
      (log (2816+k : ℕ) - log (2816 : ℕ)) ≤ 400000/(69*22)^3 := by
  let a := edge (2816:ℕ)
  let b := edge (2816+k:ℕ)
  have e0 : a=(2:ℝ)^22 := HalfGreaves.base_edge
  have ord : a≤b := by
    unfold a b edge
    apply rpow_le_rpow_of_exponent_le (by norm_num)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_add_right 2816 k) (by norm_num)
  have amin : 1427≤a := by rw [e0]; norm_num
  have atCutoff : a≤(5:ℝ)*10^10 := by rw [e0]; norm_num
  have lg : 15≤log a := by
    rw [e0,log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [log_two_gt_d9]
  have root : (2048:ℝ)≤ sqrt a := by rw [e0]; exact le_sqrt_of_sq_le (by norm_num)
  have early_bound {c : ℝ} (h : a≤c) (hc : c≤5*10^10) : D c-D a≤2/(15*2048) :=
    root_difference_upper_of_local (by linarith only [amin]) h (by norm_num) lg (by norm_num) root
      (fun t ht => theta_early_signed early (amin.trans ht.1) (ht.2.trans hc))
  have estimate : D b-D a≤2/(15*2048)+0.2*25/223600 := by
    rcases le_total b ((5:ℝ)*10^10) with earlier | later
    · linarith only [early_bound ord earlier]
    · linarith only [early_bound atCutoff le_rfl,tail_budget rh le_rfl later]
  dsimp only [D,a,b] at estimate
  rw [HalfGreaves.loglog_edge (by positivity),HalfGreaves.loglog_edge (by norm_num)] at estimate
  have budget : (2:ℝ)/(15*2048)+0.2*25/223600 ≤ 400000/(69*22)^3 := by norm_num
  linarith only [estimate,budget]

theorem greaves_mark_prefix_error_of_first_psi_remainder
    (rest : TailPrimeInputs.PsiRemainder SparsePsiEarly.bound (5*10^10) 0.81) (k : ℕ) :
    cumulative ⌊edge (2816+k : ℕ)⌋₊ - cumulative ⌊edge (2816 : ℕ)⌋₊ -
      (log (2816+k : ℕ) - log (2816 : ℕ)) ≤ 400000/(69*22)^3 :=
  greaves_mark_prefix_error_of_early_psi TailPrimeInputsRH.rh (firstPsiBand_of_remainder rest) k

#print axioms greaves_mark_prefix_error_of_first_psi_remainder

end

end OppermannP2.SchoenfeldUpstream
