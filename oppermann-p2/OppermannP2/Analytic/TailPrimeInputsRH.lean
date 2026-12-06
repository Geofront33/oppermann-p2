import OppermannP2.Analytic.TailPrimeInputs
import Main

/-! The compact Lean proof supplies Mathlib's Riemann hypothesis, leaving
only the explicit finite ψ remainders as prime-estimate inputs. -/

namespace OppermannP2.TailPrimeInputsRH

open TailPrimeInputs (PsiRemainder checkedPsiThrough)

/-- The ordinary zeta theorem has exactly the type required by Schoenfeld. -/
theorem rh : RiemannHypothesis := _root_.riemannHypothesis

theorem holdsAt_of_psi_remainders
    (early : PsiRemainder checkedPsiThrough (5*10^10) 0.81)
    (middle : PsiRemainder (5*10^10) (32*10^12) 0.88)
    (late : PsiRemainder (32*10^12) (10^19) 0.94)
    {n : ℕ} (lo : 4952*10^537 ≤ n) : HoldsAt n :=
  TailPrimeInputs.holdsAt_of_rh_and_psi_remainders rh early middle late lo

end OppermannP2.TailPrimeInputsRH
