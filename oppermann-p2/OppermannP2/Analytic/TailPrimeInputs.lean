import OppermannP2.Analytic.ButheThetaRoot
import OppermannP2.Analytic.ButheSegmentPsiStage22A
import OppermannP2.Analytic.SchoenfeldCompact
import OppermannP2.Analytic.TailVerified

/-! Prime estimates sufficient for the complete unbounded tail. The
small parameter computations are supplied by the checked Büthe modules. -/

namespace OppermannP2.TailPrimeInputs

open LegendreP2 ButheTransfer
open Chebyshev Real

/-- The two Chebyshev interfaces follow from Mathlib's RH statement and
the three finite psi bands. -/
theorem estimates_of_rh_and_psi (rh : RiemannHypothesis)
    (early : PsiBand (5*10^10) 0.81) (middle : PsiBand (32*10^12) 0.88)
    (late : PsiBand (10^19) 0.94) :
    DyadicPrimeMass.Theta4 ∧ ExplicitPrimeEstimates.ThetaRoot := by
  have root := thetaRoot_of_psi early middle late
  exact ⟨SchoenfeldUpstream.theta4_of_rh_and_buthe rh root, root⟩

/-- An explicit prime-input interface for both half-intervals throughout the tail. -/
theorem holdsAt_of_rh_and_psi (rh : RiemannHypothesis)
    (early : PsiBand (5*10^10) 0.81) (middle : PsiBand (32*10^12) 0.88)
    (late : PsiBand (10^19) 0.94) {n : ℕ} (lo : 4952*10^537 ≤ n) : HoldsAt n := by
  obtain ⟨theta, root⟩ := estimates_of_rh_and_psi rh early middle late
  exact TailVerified.holdsAt_of_theta theta root lo

abbrev checkedPsiThrough : ℝ := 4195328

/-- The part of a ψ interval strictly beyond an already checked endpoint. -/
def PsiRemainder (a b c : ℝ) : Prop :=
  ∀ x : ℝ, a < x → x ≤ b → |x-psi x| ≤ c*sqrt x

private theorem extend_psi_band {a b c d : ℝ} (checked : PsiBand a c)
    (rest : PsiRemainder a b d) (mono : c ≤ d) : PsiBand b d := by
  intro x hx hi
  by_cases earlier : x ≤ a
  · exact (checked x hx earlier).trans (mul_le_mul_of_nonneg_right mono (sqrt_nonneg _))
  · exact rest x (lt_of_not_ge earlier) hi

/-- The quartic estimate alone needs the first finite ψ bound only through `2^28`. -/
theorem theta4_of_rh_and_short_early_psi (rh : RiemannHypothesis)
    (early : PsiRemainder checkedPsiThrough ((2:ℝ)^28) 0.81) : DyadicPrimeMass.Theta4 := by
  have band := extend_psi_band psiBand_direct_4195328 early le_rfl
  intro x hx
  rcases lt_or_ge x 1427 with first | atCutoff
  · exact ExplicitChebyshevSmall.theta4_small hx first
  rcases lt_or_ge x ((2:ℝ)^28) with compact | later
  · apply ExplicitChebyshevTail.theta4_of_sqrt_error (by linarith only [hx])
    by_cases small : x ≤ 10^7
    · exact ExplicitChebyshevButhe.sqrt_error_direct (by linarith only [atCutoff])
        (by simpa only [show (10:ℝ)^7 = 10000000 by norm_num] using small)
    obtain ⟨upper, lower⟩ := theta_early_of_psi band (le_of_not_ge small) compact.le
    apply abs_le.mpr
    constructor <;> linarith only [upper, lower, sqrt_nonneg x]
  · exact SchoenfeldUpstream.theta4_tail_of_rh28 rh later

theorem theta4_of_rh_and_early_psi (rh : RiemannHypothesis)
    (early : PsiRemainder checkedPsiThrough ((2:ℝ)^32) 0.81) : DyadicPrimeMass.Theta4 := by
  exact theta4_of_rh_and_short_early_psi rh
    (fun x lo hi => early x lo (hi.trans (by norm_num)))

/-- The compact range can be covered directly by prime counts, with the
same finite initial certificate and the compact Schoenfeld estimate. -/
theorem theta4_of_rh_and_compact_theta (rh : RiemannHypothesis)
    (compact : ∀ x : ℝ, 10000019 ≤ x → x < 2^28 →
      |theta x-x| ≤ 151.3*x/(log x)^4) : DyadicPrimeMass.Theta4 := by
  intro x hx
  rcases lt_or_ge x 1427 with small | afterSmall
  · exact ExplicitChebyshevSmall.theta4_small hx small
  rcases lt_or_ge x 10000019 with direct | afterDirect
  · have lower := ExplicitChebyshevButhe.through_151.2.1 x (by linarith only [hx]) direct
    have upper := ExplicitChebyshevButhe.through_151.2.2 x afterSmall direct
    apply ExplicitChebyshevTail.theta4_of_sqrt_error (by linarith only [hx])
    rw [abs_le]
    constructor <;> linarith only [lower,upper,sqrt_nonneg x]
  rcases lt_or_ge x (2^28) with middle | afterCompact
  · exact compact x afterDirect middle
  · exact SchoenfeldUpstream.theta4_tail_of_rh28 rh afterCompact

/-- The three disjoint ψ ranges still needed after the kernel replay
through checkedPsiThrough. -/
theorem estimates_of_rh_and_psi_remainders (rh : RiemannHypothesis)
    (early : PsiRemainder checkedPsiThrough (5*10^10) 0.81)
    (middle : PsiRemainder (5*10^10) (32*10^12) 0.88)
    (late : PsiRemainder (32*10^12) (10^19) 0.94) :
    DyadicPrimeMass.Theta4 ∧ ExplicitPrimeEstimates.ThetaRoot := by
  have b₁ := extend_psi_band psiBand_direct_4195328 early le_rfl
  have b₂ := extend_psi_band b₁ middle (by norm_num)
  have b₃ := extend_psi_band b₂ late (by norm_num)
  exact ⟨theta4_of_rh_and_short_early_psi rh (fun x lo hi => early x lo (hi.trans (by norm_num))),
    thetaRoot_of_psi b₁ b₂ b₃⟩

theorem holdsAt_of_rh_and_psi_remainders (rh : RiemannHypothesis)
    (early : PsiRemainder checkedPsiThrough (5*10^10) 0.81)
    (middle : PsiRemainder (5*10^10) (32*10^12) 0.88)
    (late : PsiRemainder (32*10^12) (10^19) 0.94)
    {n : ℕ} (lo : 4952*10^537 ≤ n) : HoldsAt n := by
  obtain ⟨theta, root⟩ := estimates_of_rh_and_psi_remainders rh early middle late
  exact TailVerified.holdsAt_of_theta theta root lo

#print axioms theta4_of_rh_and_short_early_psi
#print axioms theta4_of_rh_and_compact_theta

end OppermannP2.TailPrimeInputs
