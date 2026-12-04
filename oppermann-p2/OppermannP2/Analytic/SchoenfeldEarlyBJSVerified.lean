import OppermannP2.Analytic.SchoenfeldEarlyBJS
import OppermannP2.Analytic.CompactThetaVerified
import OppermannP2.Analytic.SparsePsiEarly

/-! Instantiate the unbounded proof with the checked RH, quartic and
initial finite ψ certificates. -/

namespace OppermannP2.SchoenfeldUpstream

open LegendreP2 TailPrimeInputs

/-- The remaining segment completes the first finite ψ band. -/
theorem firstPsiBand_of_remainder
    (rest : PsiRemainder SparsePsiEarly.bound (5*10^10) 0.81) :
    ButheTransfer.PsiBand (5*10^10) 0.81 := by
  intro x hx top
  rcases le_or_gt x SparsePsiEarly.bound with direct | beyond
  · exact ButheTransfer.psiBand_sparse_33554432 x hx direct
  · exact rest x beyond top

/-- The complete unbounded branch with just the unchecked part of the
first finite ψ band as its analytic premise. -/
theorem unbounded_of_first_psi_remainder
    (rest : PsiRemainder SparsePsiEarly.bound (5*10^10) 0.81)
    {n : ℕ} (hn : 199≤n) (height : 8900≤NestedConclusion.L n) : HoldsAt n :=
  unbounded_of_early_psi TailPrimeInputsRH.rh (firstPsiBand_of_remainder rest)
    CompactThetaCount.theta4 hn height

#print axioms firstPsiBand_of_remainder
#print axioms unbounded_of_first_psi_remainder

end OppermannP2.SchoenfeldUpstream
