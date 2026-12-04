import OppermannP2.Analytic.SparsePsiCertificate.W65536D6G4.Complete33554432
import OppermannP2.Analytic.TailPrimeInputs

/-! Reduce the finite analytic input to the range past the direct replay. -/

namespace OppermannP2.SparsePsiEarly

open TailPrimeInputs (PsiRemainder checkedPsiThrough)
open Chebyshev Real

abbrev bound : ℝ := 33554432

theorem extend (rest : PsiRemainder bound (5*10^10) 0.81) :
    PsiRemainder checkedPsiThrough (5*10^10) 0.81 := by
  intro x lo hi
  rcases le_or_gt x bound with covered | later
  · exact ButheTransfer.psiBand_sparse_33554432 x ((by norm_num : (100:ℝ) ≤ checkedPsiThrough).trans lo.le)
      covered
  · exact rest x later hi

theorem theta_both {x : ℝ} (lo : 1427 ≤ x) (hi : x ≤ bound) :
    x-theta x ≤ 1.95*sqrt x ∧ 0.05*sqrt x < x-theta x := by
  rcases lt_or_ge x 10000019 with initial | later
  · exact ⟨ExplicitChebyshevButhe.through_151.2.2 x lo initial,
      ExplicitChebyshevButhe.through_151.2.1 x (by linarith only [lo]) initial⟩
  · exact ButheTransfer.theta_early_of_psi ButheTransfer.psiBand_sparse_33554432
      ((by norm_num : (10:ℝ)^7 ≤ 10000019).trans later) hi

#print axioms extend
#print axioms theta_both

end OppermannP2.SparsePsiEarly
