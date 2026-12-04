import OppermannP2.Analytic.TailPrimeInputs
import OppermannP2.RemainingBands
import OppermannP2.HalfGreavesSeventeenRows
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

set_option maxRecDepth 8192 in
/-- The remaining finite score bands and three disjoint ψ inputs suffice
for the full target. The RH argument is supplied by the imported theorem. -/
theorem target_of_remaining_bands_and_psi
    (early : PsiRemainder checkedPsiThrough (5*10^10) 0.81)
    (middle : PsiRemainder (5*10^10) (32*10^12) 0.88)
    (late : PsiRemainder (32*10^12) (10^19) 0.94)
    (beforeGreaves : ∀ n : ℕ, 2^39 < n → n < 2^55-1 → HoldsAt n)
    (afterGreaves : ∀ n : ℕ, 2^72-1 < n → (n+1)^32 ≤ (2:ℕ)^7703 → HoldsAt n)
    (quadratic : ∀ n : ℕ, InFiniteScore 30812 31552 n → HoldsAt n)
    (dyadic : ∀ n : ℕ, 2^1972 ≤ ((n+1)^2-1)^4 → n < 4952*10^537 → HoldsAt n) : Target := by
  obtain ⟨theta, root⟩ := TailPrimeInputs.estimates_of_rh_and_psi_remainders rh early middle late
  exact target_of_remaining_bands_after_greaves theta root beforeGreaves
    (fun _ lower upper => HalfGreaves.seventeen_rows theta root lower upper) afterGreaves quadratic dyadic

end OppermannP2.TailPrimeInputsRH
