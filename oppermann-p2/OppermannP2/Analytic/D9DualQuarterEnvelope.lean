import OppermannP2.Analytic.D9DualHeightEnvelope

/-! The same directed integer margin, now sampled at quarter scores. -/

namespace OppermannP2.D9Terminal

open Finset BrunBudget
open HalfTable (scale)
open FineD9 (initialWord)
open private rounded_power_bounds from OppermannP2.Analytic.D9DualHeightEnvelope

private theorem binary_power_thirty_second_bound {m : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (rate : 1/(2:ℝ)^m ≤ q^32) (d : ℕ) :
    binaryPower (-(m:ℝ)*d/32) ≤ q^d := by
  have base : binaryPower (-(m:ℝ)/32) ≤ q := by
    apply (pow_le_pow_iff_left₀ (binaryPower_pos _).le hq (by decide : 32 ≠ 0)).mp
    unfold binaryPower
    rw [← Real.rpow_natCast ((2:ℝ)^(-(m:ℝ)/32)) 32,
      ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
    rw [show (-(m:ℝ)/32)*(32:ℕ) = -(m:ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num : 0 ≤ (2:ℝ)),Real.rpow_natCast,inv_eq_one_div]
    exact rate
  have powers := pow_le_pow_left₀ (binaryPower_pos _).le base d
  convert powers using 1
  unfold binaryPower
  rw [← Real.rpow_natCast ((2:ℝ)^(-(m:ℝ)/32)) d,
    ← Real.rpow_mul (by norm_num : 0 ≤ (2:ℝ))]
  congr 1
  ring

/-- Simple rational upper bounds for both powers at an integer height. -/
theorem dual_quarter_power_bounds (d : ℕ) :
    binaryPower (-3*(d:ℝ)/32) ≤ (9371/10000:ℝ)^d ∧
      binaryPower (-5*(d:ℝ)/32) ≤ (8974/10000:ℝ)^d := by
  constructor
  · exact binary_power_thirty_second_bound (m:=3) (by norm_num) (by norm_num) d
  · exact binary_power_thirty_second_bound (m:=5) (by norm_num) (by norm_num) d

noncomputable def quarterSlowRatio : ℝ := 9371/10000
noncomputable def quarterFastRatio : ℝ := 8974/10000

/-- Round the two spatial components directly at the new height. -/
def quarterSpatialWord (d slow fast : ℕ) : ℕ :=
  ceilDiv (slow*9371^d) (10000^d)+ceilDiv (fast*8974^d) (10000^d)

theorem quarterSpatialWord_bounds (d slow fast : ℕ) :
    (slow:ℝ)*quarterSlowRatio^d+(fast:ℝ)*quarterFastRatio^d ≤ (quarterSpatialWord d slow fast:ℝ) ∧
    (quarterSpatialWord d slow fast:ℝ) ≤
      (slow:ℝ)*quarterSlowRatio^d+(fast:ℝ)*quarterFastRatio^d+2 := by
  unfold quarterSpatialWord quarterSlowRatio quarterFastRatio
  push_cast
  have slowBounds := rounded_power_bounds slow 9371 10000 d (by decide)
  have fastBounds := rounded_power_bounds fast 8974 10000 d (by decide)
  refine ⟨add_le_add ?_ ?_,?_⟩
  · exact_mod_cast slowBounds.1
  · exact_mod_cast fastBounds.1
  · linarith only [slowBounds.2,fastBounds.2]

/-- Simultaneously round and aggregate all marked words. Each marked bit
costs at most two rounding units. -/
theorem sum_quarterSpatialWord_le {ι : Type*} (marks : Finset ι) (slow fast : ι → ℕ)
    (d cap part : ℕ) (total : (∑ i∈marks, (slow i+fast i:ℕ)) ≤ cap)
    (fast_bound : part ≤ (∑ i∈marks, fast i)) :
    ((∑ i∈marks, quarterSpatialWord d (slow i) (fast i):ℕ):ℝ) ≤
      ((cap:ℝ)-part)*quarterSlowRatio^d+(part:ℝ)*quarterFastRatio^d+2*(marks.card:ℝ) := by
  let q := quarterSlowRatio^d
  let r := quarterFastRatio^d
  have nonnegative : 0 ≤ q := pow_nonneg (by norm_num [quarterSlowRatio]) _
  have order : r ≤ q := pow_le_pow_left₀ (by norm_num [quarterFastRatio])
    (by norm_num [quarterSlowRatio,quarterFastRatio]) _
  have words := sum_le_sum (s:=marks) fun i _ => (quarterSpatialWord_bounds d (slow i) (fast i)).2
  change (∑ i∈marks, (quarterSpatialWord d (slow i) (fast i):ℝ)) ≤
    (∑ i∈marks, ((slow i:ℝ)*q+(fast i:ℝ)*r+2)) at words
  rw [sum_add_distrib,sum_add_distrib,←sum_mul,←sum_mul] at words
  simp only [sum_const,nsmul_eq_mul] at words
  have whole : (∑ i∈marks, (slow i:ℝ))+(∑ i∈marks, (fast i:ℝ)) ≤ (cap:ℝ) := by
    rw [←sum_add_distrib]
    exact_mod_cast total
  have portion : (part:ℝ) ≤ (∑ i∈marks, (fast i:ℝ)) := by exact_mod_cast fast_bound
  have shared := dual_decay_of_bounds nonnegative order whole portion
  rw [Nat.cast_sum]
  change (∑ i∈marks, (quarterSpatialWord d (slow i) (fast i):ℝ)) ≤
    ((cap:ℝ)-part)*q+(part:ℝ)*r+2*(marks.card:ℝ)
  linarith only [words,shared]

noncomputable def quarterEnvelopeMargin
    (B Y anchor harmonic late squares refund slow fast rounding : ℕ) (d : ℝ) : ℝ :=
  (B:ℝ)*(3*Y-((anchor:ℝ)+1))/Y-harmonic-late-squares+refund-rounding-2
    -((B:ℝ)/Y)*d-(slow:ℝ)*quarterSlowRatio^d-(fast:ℝ)*quarterFastRatio^d

/-- The two endpoint margins bound the integer margin throughout the panel
once the integer spatial word has a rounded two-power upper bound. -/
theorem integer_margin_of_quarter_endpoints
    {B Y anchor l u h harmonic late squares refund slow fast rounding budget reserve : ℕ}
    (anchored : anchor ≤ l) (inside : l ≤ h) (below : h ≤ u)
    (live : 0 < Y) (fit : (h+1) ≤ 3*Y) (base_normal : B ≤ scale)
    (spatial : (budget:ℝ) ≤ (slow:ℝ)*quarterSlowRatio^(h-anchor) +
      (fast:ℝ)*quarterFastRatio^(h-anchor)+rounding)
    (left : (reserve:ℝ) < quarterEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding
      (l-anchor:ℕ))
    (right : (reserve:ℝ) < quarterEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding
      (u-anchor:ℕ)) :
    (reserve:ℤ) < ((B*initialWord ((h+1)) Y/scale:ℕ):ℤ) -
      ((harmonic+budget+late:ℕ):ℤ) - squares+refund := by
  let d := h-anchor
  have bound :
      min (quarterEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding (l-anchor:ℕ))
        (quarterEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding (u-anchor:ℕ)) ≤
          quarterEnvelopeMargin B Y anchor harmonic late squares refund slow fast rounding d := by
    unfold quarterEnvelopeMargin
    exact height_dual_envelope_ge_min (by exact_mod_cast Nat.sub_le_sub_right inside anchor)
      (by exact_mod_cast Nat.sub_le_sub_right below anchor)
      (by norm_num [quarterSlowRatio]) (by norm_num [quarterFastRatio])
      (Nat.cast_nonneg slow) (Nat.cast_nonneg fast)
  have positive := (lt_min left right).trans_le bound
  have gross := initial_payout_lower live fit base_normal
  have height_eq : (h:ℝ)=(anchor:ℝ)+d := by
    dsimp [d]
    rw [Nat.cast_sub (anchored.trans inside)]
    ring
  have payout_eq : (B:ℝ)*(3*Y-(((h+1):ℕ):ℝ))/Y =
      (B:ℝ)*(3*Y-((anchor:ℝ)+1))/Y-((B:ℝ)/Y)*d := by
    push_cast
    rw [height_eq]
    ring
  rw [payout_eq] at gross
  unfold quarterEnvelopeMargin at positive
  rw [Real.rpow_natCast,Real.rpow_natCast] at positive
  change (budget:ℝ) ≤ (slow:ℝ)*quarterSlowRatio^d+(fast:ℝ)*quarterFastRatio^d+rounding at spatial
  have real : (reserve:ℝ) < ((B*initialWord ((h+1)) Y/scale:ℕ):ℝ) -
      ((harmonic+budget+late:ℕ):ℝ) - squares+refund := by
    push_cast
    linarith only [positive,gross,spatial]
  apply (Int.cast_lt (R:=ℝ)).mp
  simpa only [Int.cast_sub,Int.cast_add,Int.cast_natCast] using real

#print axioms dual_quarter_power_bounds
#print axioms sum_quarterSpatialWord_le
#print axioms integer_margin_of_quarter_endpoints

end OppermannP2.D9Terminal
