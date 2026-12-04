import OppermannP2.Analytic.AdaptiveReplay
import OppermannP2.Analytic.AdaptiveSmallMoments

/-! The support profile uses exactly the orders in the directed error
replay. Each nonempty score updates the unsigned coefficients. -/

namespace OppermannP2.AdaptiveProfiles

open Finset LegendreP2 DyadicRosserSchedule
open AdaptiveReplay AdaptiveSupport AdaptiveWords
open AdaptiveMoments (weight)

abbrev Coefficients := ℕ → ℕ → ℕ

def stepProfile (orders : Orders) (coeff : Coefficients) (v : ℕ) (previous : Bool → ℕ → ℕ)
    (b : Bool) (j : ℕ) : ℕ :=
  if (packet v).ell 1 = 0 then previous b j else
    match choose orders v b j with
    | none => 0
    | some order => rowWord (coeff v) previous v b j order

def profile (orders : Orders) (coeff : Coefficients) (initial : Bool → ℕ → ℕ) :
    ℕ → Bool → ℕ → ℕ
  | 0 => initial
  | v+1 => stepProfile orders coeff (v+1) (profile orders coeff initial v)

/-- The profile recurrence bounds the weighted support of the same
polynomial used by the harmonic and pointwise estimates. -/
theorem profile_sound (root : ExplicitPrimeEstimates.ThetaRoot) (orders : Orders)
    (coeff : Coefficients) (initial : Bool → ℕ → ℕ) {w base : ℕ → ℝ}
    (nw : ∀ p, 0 ≤ w p) (nb : ∀ j, 0 ≤ base j)
    (seed : ∀ b j, base j ≤ profileValue (initial b j))
    (coefficient : ∀ {v i}, 0 < v → v ≤ 248 → i ≤ 18 →
      totalWeight w ((bucket v).powersetCard i) ≤ value (coeff v i))
    {v : ℕ} (cap : v ≤ 248) (b : Bool) (j : ℕ) :
    profileWeight w base j (rows orders v b j) ≤ profileValue (profile orders coeff initial v b j) := by
  induction v generalizing b j with
  | zero =>
      simpa [rows, profile, profileWeight] using seed b j
  | succ v ih =>
      rw [rows, profile, stepProfile]
      by_cases zero : (packet (v+1)).ell 1 = 0
      · simpa only [ite_eq_left zero] using ih (by omega) b j
      · simp only [ite_eq_right zero]
        have spec := AdaptiveReplay.choose_sound orders (v+1) b j
        cases selected : choose orders (v+1) b j with
        | none => simp [chosenUpdate, selected, profileWeight, profileValue]
        | some order =>
            have legal : AdaptiveBracket.validOrder b order ∧ order*(v+1) ≤ j ∧ order < 18 := by
              simpa only [selected] using spec
            simpa only [chosenUpdate, selected] using
              supportWord_sound (v := v+1) (level := j) (up := b) (order := order)
                (AdaptiveReplay.prefix_disjoint v) (fun _ hp => ((in_bucket (Nat.succ_pos v)).mp hp).2)
                (brackets root orders (show v ≤ 248 by omega)) nw nb (coeff (v+1))
                (profile orders coeff initial v)
                (fun i hi => coefficient (Nat.succ_pos v) cap (by
                  have h := mem_range.mp hi
                  omega))
                (ih (by omega))

/-- The two weighted archive profiles are instances of the same recurrence. -/
theorem archive_profile_sound (root : ExplicitPrimeEstimates.ThetaRoot) (orders : Orders)
    (strong : Bool) (initial : Bool → ℕ → ℕ) {base : ℕ → ℝ}
    (nb : ∀ j, 0 ≤ base j) (seed : ∀ b j, base j ≤ profileValue (initial b j))
    {v : ℕ} (cap : v ≤ 248) (b : Bool) (j : ℕ) :
    let coefficients : Coefficients := fun v i =>
      AdaptiveCoefficients.weighted (packet v) (AdaptiveSmallMoments.archiveMass v strong) i
    profileWeight (weight strong) base j (rows orders v b j) ≤
      profileValue (profile orders coefficients initial v b j) := by
  apply profile_sound root orders _ initial (fun p => by unfold weight; positivity) nb seed _ cap b j
  intro k i positive bound order
  exact AdaptiveSmallMoments.archiveCoefficients_sound root positive bound strong order

end OppermannP2.AdaptiveProfiles
