import OppermannP2.Analytic.ScoreSieveDyadicBudgetPrices
import OppermannP2.Analytic.ScoreSieveSpatialBudget
import OppermannP2.Analytic.ScoreSieveReduction
import Batteries.Tactic.OpenPrivate

namespace OppermannP2.ScoreSieveDyadicBudget

open Finset Real LegendreP2.FullScore
open private diagonalDecay positiveDecay from OppermannP2.Analytic.ScoreSieveSpatialBudget

noncomputable section

def rawTaperedEnvelope (X : ℝ) : ℝ :=
  let L := log X
  let J := ScoreSieveSpatialBudget.comparison L
  ScoreSieveSpatialBudget.crossed J *
    (37 * X ^ diagonalExponent + 180 * X ^ positiveExponent) +
  ScoreSieveSpatialBudget.below J *
    (175 * X ^ positiveExponent + (9 * L + 1) * X ^ beta) +
  2 * 0.38 * 0.70 * L ^ 2 * X ^ (0.282 : ℝ)

private theorem taperedEnvelope_nonneg {L : ℝ} (hL : 1430 ≤ L) :
    0 ≤ ScoreSieveSpatialBudget.taperedEnvelope L := by
  have hL₀ : 0 ≤ L := by linarith
  have hlog : 0 ≤ log (1104 * L) := log_nonneg (by linarith)
  unfold ScoreSieveSpatialBudget.taperedEnvelope ScoreSieveSpatialBudget.envelopeWith
    ScoreSieveSpatialBudget.comparison ScoreSieveSpatialBudget.crossed ScoreSieveSpatialBudget.below
  dsimp only
  positivity

/-- The unnormalized dyadic total is exactly the declared normalized
envelope at the lower certified radius and volume. -/
theorem raw_taperedEnvelope_eq {X : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X) :
    rawTaperedEnvelope X =
      ((0.4851 * sqrt X) * (0.56 / (0.124 * log X))) *
        ScoreSieveSpatialBudget.taperedEnvelope (log X) := by
  have hlog : 0 < log X := by linarith
  have power (b : ℝ) : sqrt X * exp (-(1 / 2 - b) * log X) = X ^ b := by
    rw [sqrt_eq_rpow, rpow_def_of_pos xp, ← exp_add, rpow_def_of_pos xp]
    congr 1
    ring
  have h1 : sqrt X * exp (-diagonalDecay * log X) = X ^ diagonalExponent := by
    exact power diagonalExponent
  have h2 : sqrt X * exp (-positiveDecay * log X) = X ^ positiveExponent := by
    exact power positiveExponent
  have h3 : sqrt X * exp (-log X / 58) = X ^ beta := by
    rw [show -log X / 58 = -(1 / 2 - beta) * log X by norm_num; ring]
    exact power beta
  have h4 : sqrt X * exp (-0.218 * log X) = X ^ (0.282 : ℝ) := by
    convert power 0.282 using 3
    norm_num
  unfold rawTaperedEnvelope ScoreSieveSpatialBudget.taperedEnvelope ScoreSieveSpatialBudget.envelopeWith
  dsimp only
  rw [← h1, ← h2, ← h3, ← h4]
  field_simp
  ring

/-- Normalize the actual bound once its three dyadic prices have been
charged to the two mask classes and the small-axis term. -/
theorem normalize_tapered_price {X radius volume error : ℝ} (xp : 0 < X)
    (hL : 1430 ≤ log X) (hr : 0.4851 * sqrt X ≤ radius)
    (hv : 0.56 / (0.124 * log X) ≤ volume) (herror : error ≤ rawTaperedEnvelope X) :
    error ≤ (radius * volume) * ScoreSieveSpatialBudget.taperedEnvelope (log X) := by
  have hp : 0 < log X := by linarith
  rw [raw_taperedEnvelope_eq xp hL] at herror
  refine herror.trans (mul_le_mul_of_nonneg_right ?_ (taperedEnvelope_nonneg hL))
  apply mul_le_mul hr hv (by positivity)
  exact (show 0 ≤ 0.4851 * sqrt X by positivity).trans hr

theorem raw_of_charges {X error crossedPrice belowPrice tinyPrice : ℝ}
    (hL : 1430 ≤ log X)
    (weighted : error ≤
      ScoreSieveSpatialBudget.crossed (ScoreSieveSpatialBudget.comparison (log X)) * crossedPrice +
      ScoreSieveSpatialBudget.below (ScoreSieveSpatialBudget.comparison (log X)) * belowPrice + tinyPrice)
    (crossed : crossedPrice ≤ 37 * X ^ diagonalExponent + 180 * X ^ positiveExponent)
    (below : belowPrice ≤ 175 * X ^ positiveExponent + (9 * log X + 1) * X ^ beta)
    (tiny : tinyPrice ≤ 2 * 0.38 * 0.70 * (log X) ^ 2 * X ^ (0.282 : ℝ)) :
    error ≤ rawTaperedEnvelope X := by
  have hJ : 0 ≤ ScoreSieveSpatialBudget.comparison (log X) := by
    unfold ScoreSieveSpatialBudget.comparison
    have hlog : 0 ≤ log (1104 * log X) := log_nonneg (by linarith)
    positivity
  unfold rawTaperedEnvelope
  refine weighted.trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left crossed ?_) (mul_le_mul_of_nonneg_left below ?_)) tiny)
  · unfold ScoreSieveSpatialBudget.crossed
    positivity
  · unfold ScoreSieveSpatialBudget.below
    positivity

/-- Retain the actual sets of crossed, below-threshold, and tiny boxes up
to the final scalar charge. -/
theorem raw_of_dyadic_prices {X radius error : ℝ} (xp : 0 < X) (hL : 1430 ≤ log X)
    (hr : 0.4851 * sqrt X ≤ radius) {crossed below tiny : Finset Cell}
    (gcross : Footprint X crossed) (gbelow : Footprint X below) (gtiny : Footprint X tiny)
    (hcross : ∀ k ∈ crossed, X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row k)
    (htcross : ∀ k ∈ tiny, X ^ physicalAlpha / 2 ≤ LegendreP2.FullScore.row k)
    (hsmall : ∀ k ∈ tiny, min (LegendreP2.FullScore.row k) (LegendreP2.FullScore.col k) < X ^ (0.02 : ℝ))
    (herror : error ≤
      ScoreSieveSpatialBudget.crossed (ScoreSieveSpatialBudget.comparison (log X)) *
        (∑ k ∈ crossed, (unfoldedPrice X radius k + foldedPrice X radius k)) +
      ScoreSieveSpatialBudget.below (ScoreSieveSpatialBudget.comparison (log X)) *
        (∑ k ∈ below, unfoldedPrice X radius k) +
      (∑ k ∈ tiny, 2 * area k)) :
    error ≤ rawTaperedEnvelope X :=
  raw_of_charges hL herror (crossed_price_sum xp hL hr gcross hcross)
    (below_price_sum xp hL hr gbelow) (tiny_crossed_area_sum xp hL gtiny htcross hsmall)

open TentTailCount ScoreSievePhysical ScoreSieveFirstLayer in
/-- The absolute raw dyadic estimate implies the normalized spatial input
for the actual odd triangular sieve. -/
theorem spatial_of_tapered_raw {n A B : ℕ} (theta : LegendreP2.DyadicPrimeMass.Theta4)
    (height : 1430 ≤ logReference n)
    (length : 0.99 * sqrt (reference n) ≤ ((B - A : ℕ) : ℝ))
    (raw : ∀ terminal : ℕ → ℤ,
      (∀ p ∈ primesBelow (cutoff n), ∃ w > 0, (terminal p, w) ∈ EulerScoreLaw.law p) →
      |signedRemainder n A B terminal| ≤ rawTaperedEnvelope (reference n)) :
    ScoreSieveReduction.TaperedSpatialBound n A B := by
  have xp : 0 < reference n := by
    by_contra! h
    have hn : 0 ≤ reference n := Nat.cast_nonneg _
    have hz : reference n = 0 := le_antisymm h hn
    change 1430 ≤ log (reference n) at height
    rw [hz, log_zero] at height
    norm_num at height
  have hL : 0 < logReference n := by linarith
  have hrad : 0.4851 * sqrt (reference n) ≤ (halfRadius (B - A) : ℝ) := by
    have h := mul_le_mul_of_nonneg_left length (by norm_num : (0 : ℝ) ≤ 0.49)
    rw [← mul_assoc, show (0.49 : ℝ) * 0.99 = 0.4851 by norm_num] at h
    exact h.trans (ScoreSieveCount.radius_of_window height length).1
  have hV : 0.56 / (0.124 * logReference n) ≤ Volume.sieveVolume (cutoff n) := by
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show (0.56 : ℝ) = 14 / 25 by norm_num, show (0.124 : ℝ) = 31 / 250 by norm_num]
    exact (volume_lower_at theta height).le
  intro terminal hterminal
  exact normalize_tapered_price xp height hrad hV (raw terminal hterminal)

end

end OppermannP2.ScoreSieveDyadicBudget
